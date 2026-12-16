import re
#!/usr/bin/env python3
"""Generate pure-kernel Lean 4 r31_parallel_push odd-c sieve modules.

Architecture:
- W = 240 (16 * 3 * 5), 3 bands [2^50, 2^55), [2^55, 2^62), [2^62, oddB).
- 6 sieve buckets bi = 0..5 + Case 1 (sumCertListSkip5) + Case 2 (sumCertList).
- Zero A SearchTrees: A oracles use stripTwos + orbit15 + O_sq/O_ns + M2 = 524,287.
- Primary bitmask modulus M = 2,000,003 (prime); Case 1/2 modulus M_C = 262,139 (prime).
- em0 <= em1 <= em2 and em_all = em_sq | em_2sq | em_ns via (m1 &&& m2 = m1).
- Packed sparse trees, sparse KeyListTrees, direct pairs (nb*nc <= TH), and masked diff chunks.
"""
import json, math, os, re, shutil, time
from collections import defaultdict

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SIEVE_DIR = os.path.join(BASE, "sieve")
SRC = os.path.join(SIEVE_DIR, "src")
os.makedirs(SRC, exist_ok=True)

# Clean previously generated files unless R31_KEEP_EXISTING=1
KEEP = {"OddSieveCore.lean", "CovNsCore.lean"}
if os.environ.get("R31_KEEP_EXISTING", "0") != "1":
    for fn in os.listdir(SRC):
        if fn.endswith(".lean") and fn not in KEEP:
            os.remove(os.path.join(SRC, fn))

# Exact constants (must match OddCutoff.lean and OddSieveCore.lean)
LO50 = 1 << 50
ODD_B = 32792506922539074408
XMAX = 5726474213
B55 = 1 << 55
B62 = 1 << 62
BLO = [0, 360287970189640, 461168601842738791]
CHI = [B55, B62, ODD_B]
AHI = [B55, B62, 29513256230285166968]

assert XMAX * XMAX < ODD_B <= (XMAX + 1) ** 2
assert (BLO[1] - 1) * 100 < B55 < BLO[1] * 100
assert (BLO[2] - 1) * 10 < B62 < BLO[2] * 10
assert 9 * ODD_B <= 10 * AHI[2]
assert (1 << 6483) <= ODD_B ** 100 and (ODD_B - 1) ** 100 < (1 << 6483)
assert ODD_B < (1 << 65)

# Tunable parameters
M = int(os.environ.get("R31_M", "2000003"))
M2 = int(os.environ.get("R31_M2", "524287"))
M_C1 = 262139
M_C2 = 262139
W = 240
TH = int(os.environ.get("R31_TH", "400"))
HEX_CHUNK = 4096
MAX_HITS_CHUNK = int(os.environ.get("R31_MAX_HITS", "2800"))
MAX_ROWS_CHUNK = int(os.environ.get("R31_MAX_ROWS", "420"))
MAX_PACK_PAIRS = 8
MAX_DIRECT_PAIRS_FILE = 3000
MAX_DIRECT_MOD_PAIRS = 30
SHIFT_CHECKS_FILE = 4000
COV_TARGET = 4500
COV_MAX_SPAN = 2048
FAM_SLICE = 1500
T_NS_SPLIT = 10  # odd x < 10 -> x in {1, 3, 5, 7, 9}
BUCK_STEP = 4500

HDR = """set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
"""

# Parse exact oddPrimes271 and oddFamilies from OddCutoff.lean
cutoff_txt = open(os.path.join(BASE, "analytic/src/OddCutoff.lean")).read()
ODD_PRIMES_271 = [int(x) for x in re.findall(
    r"\d+", re.search(r"def oddPrimes271 : List ℕ := (\[[\s\S]*?\n  \])", cutoff_txt).group(1))]
assert len(ODD_PRIMES_271) == 57
fam_block = re.search(r"def oddFamilies : List \(ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ\) :=\n  \[([\s\S]*?)\n  \]", cutoff_txt).group(1)
FAMILIES = [tuple(int(x) for x in m) for m in re.findall(r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", fam_block)]
assert len(FAMILIES) == 77

def sqfree271(x):
    return all(x % (p * p) != 0 for p in ODD_PRIMES_271)

def iroot_floor_strict(L, k):
    r = int(round((L - 1) ** (1.0 / k)))
    while (r + 1) ** k < L:
        r += 1
    while r > 0 and r ** k >= L:
        r -= 1
    assert r ** k < L <= (r + 1) ** k
    return r

RB4, RB5, RB6, RB7 = [iroot_floor_strict(ODD_B, k) for k in (4, 5, 6, 7)]
SQ_B2 = iroot_floor_strict(XMAX + 1, 2)
SQ_B3 = iroot_floor_strict(XMAX + 1, 3)
SM1_L = XMAX + 1
SM1_B = [iroot_floor_strict(SM1_L, k) for k in (4, 5, 6, 7)]
SM2_L = 2 * XMAX + 2
SM2_B = [iroot_floor_strict(SM2_L, k) for k in (4, 5, 6, 7)]
print(f"M={M}, M2={M2}, TH={TH}, RB={[RB4,RB5,RB6,RB7]}, SQ_B={[SQ_B2,SQ_B3]}", flush=True)

def orbit15(n):
    r = n % 15
    if r == 0: return 0
    if r in (5, 10): return 1
    if r in (3, 6, 9, 12): return 2
    if r in (1, 2, 4, 8): return 3
    return 4

def band_of_c(c):
    return 0 if c < B55 else (1 if c < B62 else 2)

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

assert is_prime(M) and is_prime(M2) and is_prime(M_C1) and is_prime(M_C2)

t0 = time.time()

# ---------------------------------------------------------------------------
# 1. Enumerate C_sq, C_ns, C_sq_roots
# ---------------------------------------------------------------------------
c_sq_all = set()
c_ns_all = set()
c_sq_roots = set()
for fi, (y, z, w, u, t, xlo, xhi) in enumerate(FAMILIES):
    assert xlo % 2 == 1 and xhi % 2 == 1 and xlo <= xhi
    is_sq = (y == 1 and w == 1 and t == 1)
    base = (y ** 5) * (z ** 6) * (w ** 7) * (u ** 8) * (t ** 9)
    rbase = (z ** 3) * (u ** 4)
    g = y * z * w * u * t
    for x in range(xlo, xhi + 1, 2):
        if sqfree271(x) and math.gcd(x, g) == 1:
            c = base * (x ** 4)
            assert LO50 <= c < ODD_B and c % 2 == 1
            if is_sq:
                X = x * x * rbase
                assert X * X == c and X <= XMAX
                c_sq_all.add(c)
                c_sq_roots.add(X)
            else:
                c_ns_all.add(c)

assert len(c_sq_all) == 30029 and len(c_ns_all) == 7189 and len(c_sq_roots) == 30029
assert c_sq_all.isdisjoint(c_ns_all)
c_sq_roots_sorted = sorted(c_sq_roots)
print(f"C enumerated: sq={len(c_sq_all)}, ns={len(c_ns_all)}, tot={len(c_sq_all)+len(c_ns_all)} ({time.time()-t0:.2f}s)", flush=True)

# ---------------------------------------------------------------------------
# 2. Enumerate odd 4-full < ODD_B split into O_sq and O_ns, plus prime sieve
# ---------------------------------------------------------------------------
sieve = bytearray(b"\x01") * (RB4 + 2)
sieve[0] = sieve[1] = 0
for i in range(2, int((RB4 + 1) ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i : RB4 + 2 : i] = b"\x00" * ((RB4 + 1 - i * i) // i + 1)
odd_primes = [i for i in range(3, RB4 + 1, 2) if sieve[i]]

# Also collect smallest prime factor for bad-divisor lookup up to RB4
# For O_ns numbers, we know all prime factors are in odd_primes!
o_sq_set = set()
for v in range(1, SQ_B3 + 1, 2):
    v3 = v ** 3
    if v3 > XMAX: break
    for u in range(1, SQ_B2 + 1, 2):
        s = u * u * v3
        if s > XMAX: break
        o_sq_set.add(s * s)

o_all = []
o_primes_map = {}  # n -> list of odd prime factors (only stored for subgroup witnesses)
def gen_odd(idx, cur):
    o_all.append(cur)
    for j in range(idx, len(odd_primes)):
        p = odd_primes[j]
        p4 = p ** 4
        if cur * p4 >= ODD_B:
            break
        u = cur * p4
        while u < ODD_B:
            gen_odd(j + 1, u)
            u *= p
gen_odd(0, 1)
o_all.sort()
assert len(o_all) == 153924
o_ns_list = [n for n in o_all if n not in o_sq_set]
o_sq_list = sorted(o_sq_set)
assert len(o_sq_list) == 60097 and len(o_ns_list) == 93827

u_sm1 = [n for n in o_all if n <= XMAX]
u_sm2 = [n for n in o_all if n < SM2_L]
assert len(u_sm1) == 418 and len(u_sm2) == 497
print(f"O enumerated: sq={len(o_sq_list)}, ns={len(o_ns_list)}, sm1={len(u_sm1)}, sm2={len(u_sm2)} ({time.time()-t0:.2f}s)", flush=True)

# Organize O_sq and O_ns by r240
O_sq = defaultdict(list)
for n in o_sq_list: O_sq[n % W].append(n)
O_ns = defaultdict(list)
for n in o_ns_list: O_ns[n % W].append(n)
O_sq_keys = sorted(O_sq.keys())
O_ns_keys = sorted(O_ns.keys())
assert len(O_sq_keys) == 12 and len(O_ns_keys) == 120

# Helper: find smallest bad prime divisor for a subgroup-failing 4-full odd n
BAD_SMALL_178 = [p for p in odd_primes if p < 200 and (p % 8 not in (1, 7))]
BAD_SMALL_14 = [p for p in odd_primes if p < 200 and (p % 4 != 1)]
BAD_SMALL_138 = [p for p in odd_primes if p < 200 and (p % 8 not in (1, 3))]

def smallest_bad_divisor(n, is_good, bad_small):
    for p in bad_small:
        if n % p == 0:
            return ("small", p)
    # Factor out using odd_primes (since n is 4-full odd < oddB, every prime factor <= RB4 = 75673!)
    rem = n
    for p in odd_primes:
        if p * p * p * p > rem:
            break
        if rem % p == 0:
            while rem % p == 0:
                rem //= p
            if not is_good(p):
                return ("tree", p)
            if rem == 1:
                break
    assert rem == 1 or is_good(rem), f"Unexpected rem={rem} for n={n}"
    return ("good", 0)

def good178(d): return d % 8 in (1, 7)
def good14(d): return d % 4 == 1
def good138(d): return d % 8 in (1, 3)

# Split C and B by band and residue
# C kinds: 0=c_sq, 1=c_ns, 2=c_ns14, 3=c_ns138
C_BUCK = {(bd, ck): defaultdict(list) for bd in range(3) for ck in range(4)}
for c in sorted(c_sq_all):
    C_BUCK[(band_of_c(c), 0)][c % W].append(c)

bad14_trees = defaultdict(list)   # (bd, rc) -> list of (n, p)
bad138_trees = defaultdict(list)
cnt_c14 = cnt_c138 = 0
for c in sorted(c_ns_all):
    bd = band_of_c(c)
    rc = c % W
    C_BUCK[(bd, 1)][rc].append(c)
    if rc % 16 in (1, 9):  # only needed when b is sq (bi=4, 5)
        if rc % 4 == 1 and rc % 3 != 0:
            tag, p = smallest_bad_divisor(c, good14, BAD_SMALL_14)
            if tag == "good":
                C_BUCK[(bd, 2)][rc].append(c); cnt_c14 += 1
            elif tag == "tree":
                bad14_trees[(bd, rc)].append((c, p))
        if rc % 8 in (1, 3) and rc % 5 != 0:
            tag, p = smallest_bad_divisor(c, good138, BAD_SMALL_138)
            if tag == "good":
                C_BUCK[(bd, 3)][rc].append(c); cnt_c138 += 1
            elif tag == "tree":
                bad138_trees[(bd, rc)].append((c, p))

# B kinds: 0=b_sq, 1=b_ns, 2=b_ns178
B_BUCK = {(bd, bk): defaultdict(list) for bd in range(3) for bk in range(3)}
for n in o_sq_list:
    rb = n % W
    for bd in range(3):
        if BLO[bd] <= n < CHI[bd]:
            B_BUCK[(bd, 0)][rb].append(n)

# Pre-classify O_ns for 178 once (only rb % 8 == 1, rb % 3 != 0, rb % 5 != 0)
bad178_per_r = defaultdict(dict)  # rb -> {n: p}
o_ns178_r = defaultdict(set)
for n in o_ns_list:
    rb = n % W
    for bd in range(3):
        if BLO[bd] <= n < CHI[bd]:
            B_BUCK[(bd, 1)][rb].append(n)
    if rb % 16 in (1, 9) and rb % 3 != 0 and rb % 5 != 0:
        tag, p = smallest_bad_divisor(n, good178, BAD_SMALL_178)
        if tag == "good":
            o_ns178_r[rb].add(n)
            for bd in range(3):
                if BLO[bd] <= n < CHI[bd]:
                    B_BUCK[(bd, 2)][rb].append(n)
        elif tag == "tree":
            bad178_per_r[rb][n] = p

bad178_trees = {}
for bd in range(3):
    for rb in range(1, W, 2):
        if rb in bad178_per_r:
            pts = [(n, bad178_per_r[rb][n]) for n in B_BUCK[(bd, 1)][rb] if n in bad178_per_r[rb]]
            if pts:
                bad178_trees[(bd, rb)] = sorted(pts)

tot_bad_tree_entries = (sum(len(v) for v in bad14_trees.values()) +
                        sum(len(v) for v in bad138_trees.values()) +
                        sum(len(v) for v in bad178_trees.values()))
print(f"Subgroups: c_ns14={cnt_c14}, c_ns138={cnt_c138}, bad_tree_entries={tot_bad_tree_entries} ({time.time()-t0:.2f}s)", flush=True)

# ---------------------------------------------------------------------------
# 3. Determine all active (bd, bi, rb, rc) pairs & direct vs masked split
# ---------------------------------------------------------------------------
# Bucket specs: bi -> (ck, bk, ak)
BUCK_SPECS = [
    (0, 2, 1),  # 0: c_sq, b_ns178, a_2sq
    (0, 1, 2),  # 1: c_sq, b_ns, a_ns
    (1, 0, 2),  # 2: c_ns, b_sq, a_ns
    (1, 1, 3),  # 3: c_ns, b_ns, a_all
    (2, 0, 0),  # 4: c_ns14, b_sq, a_sq
    (3, 0, 1),  # 5: c_ns138, b_sq, a_2sq
]
CK_NAME = ["CSq", "CNs", "CNs14", "CNs138"]
BK_NAME = ["BSq", "BNs", "BNs178"]
AK_NAME = ["ASq", "A2Sq", "ANs", "AAll"]

# Precompute A base non-empty residues ra (multiple of 16)
A_BASE_RAS = {0: set(), 1: set(), 2: set()}
for ru in O_sq_keys:
    for v in range(4, 65):
        ra = ((ru << v) % W)
        A_BASE_RAS[v % 2].add(ra)
for ru in O_ns_keys:
    for v in range(4, 65):
        A_BASE_RAS[2].add((ru << v) % W)
A_BASE_RAS[3] = A_BASE_RAS[0] | A_BASE_RAS[1] | A_BASE_RAS[2]
print(f"A non-empty ra counts: { {k: len(v) for k, v in A_BASE_RAS.items()} }", flush=True)

direct_pairs = []  # (bd, bi, rb, rc, ra)
masked_pairs = []  # (bd, bi, rb, rc, ra, dir) dir='fwd' (nb<=nc) or 'rev' (nc<nb)
empty_ra_pairs = []  # (bd, bi, rb, rc, ra) where ra not in A_BASE_RAS[ak]

need_bm_C = set()  # (bd, ck, rc)
need_bm_B = set()  # (bd, bk, rb)
need_A_dir = set()  # (bd, ak, ra)
need_A_fwd = set()  # (bd, ak, ra)
need_A_rev = set()  # (bd, ak, ra)

for bd in range(3):
    for bi, (ck, bk, ak) in enumerate(BUCK_SPECS):
        for rb in range(1, W, 2):
            bs = B_BUCK[(bd, bk)].get(rb)
            if not bs: continue
            r16 = rb % 16
            for rc in range(r16, W, 16):
                if (rb % 3 == 0 and rc % 3 == 0) or (rb % 5 == 0 and rc % 5 == 0):
                    continue
                cs = C_BUCK[(bd, ck)].get(rc)
                if not cs: continue
                ra = (rc - rb) % W
                if ra not in A_BASE_RAS[ak]:
                    empty_ra_pairs.append((bd, bi, rb, rc, ra))
                    continue
                nb, nc = len(bs), len(cs)
                need_A_dir.add((bd, ak, ra))
                if nb * nc <= TH:
                    direct_pairs.append((bd, bi, rb, rc, ra))
                elif nb <= nc:
                    masked_pairs.append((bd, bi, rb, rc, ra, "fwd"))
                    need_bm_C.add((bd, ck, rc))
                    need_A_fwd.add((bd, ak, ra))
                else:
                    masked_pairs.append((bd, bi, rb, rc, ra, "rev"))
                    need_bm_B.add((bd, bk, rb))
                    need_A_rev.add((bd, ak, ra))

# Propagate A needs: AAll -> {ASq, A2Sq, ANs} (if ra non-empty), and bd=2 -> bd=1 -> bd=0
def propagate_A(s):
    res = set(s)
    for bd, ak, ra in list(res):
        if ak == 3:
            for bak in (0, 1, 2):
                if ra in A_BASE_RAS[bak]:
                    res.add((bd, bak, ra))
    for bd, ak, ra in list(res):
        for b2 in range(bd):
            res.add((b2, ak, ra))
    return res

all_A_fwd = propagate_A(need_A_fwd)
all_A_rev = propagate_A(need_A_rev)
all_A_any = propagate_A(need_A_dir | need_A_fwd | need_A_rev)

tot_dp_ops = sum(len(B_BUCK[(bd, BUCK_SPECS[bi][1])][rb]) * len(C_BUCK[(bd, BUCK_SPECS[bi][0])][rc])
                 for bd, bi, rb, rc, _ in direct_pairs)
tot_mp_rows = sum(min(len(B_BUCK[(bd, BUCK_SPECS[bi][1])][rb]), len(C_BUCK[(bd, BUCK_SPECS[bi][0])][rc]))
                  for bd, bi, rb, rc, _, _ in masked_pairs)
n_fwd_mp = sum(1 for p in masked_pairs if p[5] == "fwd")
n_rev_mp = sum(1 for p in masked_pairs if p[5] == "rev")
print(f"Pairs: empty_ra={len(empty_ra_pairs)}, direct={len(direct_pairs)} ({tot_dp_ops} ops), "
      f"masked={len(masked_pairs)} (fwd={n_fwd_mp}, rev={n_rev_mp}, rows={tot_mp_rows})", flush=True)
print(f"Masks: bm_C={len(need_bm_C)}, bm_B={len(need_bm_B)}, "
      f"A_any={len(all_A_any)}, A_fwd={len(all_A_fwd)}, A_rev={len(all_A_rev)}", flush=True)

# ---------------------------------------------------------------------------
# 4. Build A sets & bitmasks (em, emRev, em2) via shifts
# ---------------------------------------------------------------------------
A_SET = defaultdict(set)  # (bd, ak, ra) -> set of a
A_EM = {}
A_EMREV = {}
A_EM2 = {}

def add_a_shifts(bd, bak, ra):
    lo = 0 if bd == 0 else AHI[bd - 1]
    hi = AHI[bd]
    par = bak if bak in (0, 1) else 2
    src = O_sq if bak in (0, 1) else O_ns
    orb = orbit15(ra)
    em = A_EM[(bd - 1, bak, ra)] if bd > 0 and (bd - 1, bak, ra) in A_EM else 0
    emrev = A_EMREV[(bd - 1, bak, ra)] if bd > 0 and (bd - 1, bak, ra) in A_EMREV else 0
    em2 = A_EM2[(bd - 1, bak, ra)] if bd > 0 and (bd - 1, bak, ra) in A_EM2 else 0
    aset = set(A_SET[(bd - 1, bak, ra)]) if bd > 0 else set()
    shift_cnt = 0
    for ru, xs in src.items():
        if orbit15(ru) != orb: continue
        vs = [v for v in range(4, 65) if ((ru << v) % W == ra) and (par == 2 or v % 2 == par)]
        if not vs: continue
        for u in xs:
            for v in vs:
                a = u << v
                if a >= hi: break
                if a >= lo:
                    aset.add(a)
                    r = a % M
                    em |= 1 << r
                    emrev |= 1 << ((M - r) % M)
                    em2 |= 1 << (a % M2)
                    shift_cnt += 1
    A_SET[(bd, bak, ra)] = aset
    A_EM[(bd, bak, ra)] = em
    A_EMREV[(bd, bak, ra)] = emrev
    A_EM2[(bd, bak, ra)] = em2
    return shift_cnt

tot_shifts_checked = 0
for bd in range(3):
    for bak in (0, 1, 2):
        for ra in sorted(A_BASE_RAS[bak]):
            if (bd, bak, ra) in all_A_any:
                tot_shifts_checked += add_a_shifts(bd, bak, ra)
    for ra in sorted(A_BASE_RAS[3]):
        if (bd, 3, ra) in all_A_any:
            em = emrev = em2 = 0
            aset = set()
            for bak in (0, 1, 2):
                if (bd, bak, ra) in A_SET:
                    em |= A_EM[(bd, bak, ra)]
                    emrev |= A_EMREV[(bd, bak, ra)]
                    em2 |= A_EM2[(bd, bak, ra)]
                    aset |= A_SET[(bd, bak, ra)]
            A_SET[(bd, 3, ra)] = aset
            A_EM[(bd, 3, ra)] = em
            A_EMREV[(bd, 3, ra)] = emrev
            A_EM2[(bd, 3, ra)] = em2
print(f"A bitmasks built: tot_shifts={tot_shifts_checked} ({time.time()-t0:.2f}s)", flush=True)

# ---------------------------------------------------------------------------
# Serialization helpers
# ---------------------------------------------------------------------------
def build_st(arr):
    if not arr:
        return "SearchTree.empty"
    mid = len(arr) // 2
    return f"SearchTree.node {arr[mid]} ({build_st(arr[:mid])}) ({build_st(arr[mid+1:])})"

def build_kt(items):
    if not items:
        return "KeyTree.empty"
    mid = len(items) // 2
    k, v = items[mid]
    return f"KeyTree.node {k} {v} ({build_kt(items[:mid])}) ({build_kt(items[mid+1:])})"

def build_klt(items):
    if not items:
        return "KeyListTree.empty"
    mid = len(items) // 2
    k, vs = items[mid]
    vstr = "[" + ",".join(map(str, vs)) + "]"
    return f"KeyListTree.node {k} {vstr} ({build_klt(items[:mid])}) ({build_klt(items[mid+1:])})"

def hex_tree_int(n, chunk_digits=HEX_CHUNK):
    if n == 0:
        return "0"
    h = format(n, "x")
    def rec(s):
        if len(s) <= chunk_digits:
            return "0x" + (s.lstrip("0") or "0")
        mc = max(1, (len(s) // chunk_digits) // 2)
        split = mc * chunk_digits
        hi, lo = s[:-split], s[-split:]
        bits = split * 4
        if not hi.lstrip("0"):
            return rec(lo)
        if not lo.lstrip("0"):
            return f"({rec(hi)} <<< {bits})"
        return f"({rec(lo)} ||| ({rec(hi)} <<< {bits}))"
    return rec(h)

def write_mod(mod, imports, body):
    path = os.path.join(SRC, f"{mod}.lean")
    content = "".join(f"import {imp}\n" for imp in imports) + f"namespace JSP000780.Finite\n{HDR}\n" + body + "\nend JSP000780.Finite\n"
    if os.path.exists(path) and open(path).read() == content:
        return
    with open(path, "w") as f:
        f.write(content)

waves = []  # list of {"name": str, "tier": "light"|"heavy", "mods": [...]}
def add_wave(name, tier, mods):
    if mods:
        waves.append({"name": name, "tier": tier, "mods": list(mods)})

# ---------------------------------------------------------------------------
# Wave 0: O_sq (12 files), O_ns (packed by orbit, ~30 files), CSqRoots (4+1), USmall
# ---------------------------------------------------------------------------
w0 = []
for r in O_sq_keys:
    mod = f"OSq{r}"
    w0.append(mod)
    write_mod(mod, ["OddSieveCore"], f"def oSq{r} : SearchTree := {build_st(O_sq[r])}")

# Pack O_ns grouped by orbit15, 4 residues per file
ons_mod_of = {}
ons_orb_mods = defaultdict(list)
for orb in range(5):
    rs = [r for r in O_ns_keys if orbit15(r) == orb]
    for i in range(0, len(rs), 4):
        grp = rs[i:i+4]
        mod = f"ONsO{orb}_{i//4}"
        w0.append(mod)
        ons_orb_mods[orb].append(mod)
        lines = []
        for r in grp:
            ons_mod_of[r] = mod
            lines.append(f"def oNs{r} : SearchTree := {build_st(O_ns[r])}")
        write_mod(mod, ["OddSieveCore"], "\n".join(lines))

# CSqRoots split into 4 sorted balanced subtrees
def split_4(arr):
    n = len(arr)
    m1 = n // 2
    m0 = m1 // 2
    m2 = m1 + 1 + (n - m1 - 1) // 2
    return (arr[:m0], arr[m0], arr[m0+1:m1], arr[m1], arr[m1+1:m2], arr[m2], arr[m2+1:])

r0, rm0, r1, rm1, r2, rm2, r3 = split_4(c_sq_roots_sorted)
for idx, part in enumerate((r0, r1, r2, r3)):
    mod = f"CSqR{idx}"
    w0.append(mod)
    write_mod(mod, ["OddSieveCore"], f"def cSqR{idx} : SearchTree := {build_st(part)}")

# U_small1 (418), U_small2 (497), U_small2 split mod 8, E_case1
e_case1 = sorted({w << k for w in u_sm1 for k in range(2, 34) if (w << k) <= XMAX})
assert len(e_case1) == 1590
u_sm2_m8 = {r: [n for n in u_sm2 if n % 8 == r] for r in (1, 3, 5, 7)}
usm_lines = [
    f"def uSm1 : SearchTree := {build_st(u_sm1)}",
    f"def uSm2 : SearchTree := {build_st(u_sm2)}",
    f"def eCase1 : SearchTree := {build_st(e_case1)}",
]
for r in (1, 3, 5, 7):
    usm_lines.append(f"def uSm2_{r} : SearchTree := {build_st(u_sm2_m8[r])}")
usm_lines.append(f"theorem hUSm1Cov : (List.range' 0 {SM1_B[0]//2 + 1}).all (fun i => (fastOddAt {SM1_L} {SM1_B[1]} {SM1_B[2]} {SM1_B[3]} (2 * i + 1)).all uSm1.has) = true := by decide")
usm_lines.append(f"theorem hUSm2Cov : (List.range' 0 {SM2_B[0]//2 + 1}).all (fun i => (fastOddAt {SM2_L} {SM2_B[1]} {SM2_B[2]} {SM2_B[3]} (2 * i + 1)).all uSm2.has) = true := by decide")
usm_lines.append("theorem hECase1Cov : coverCase1Even sieveOddXMAX eCase1 uSm1.values = true := by decide")
usm_lines.append("theorem hUSm2Split : uSm2.values.all (fun n => match n % 8 with | 1 => uSm2_1.has n | 3 => uSm2_3.has n | 5 => uSm2_5.has n | 7 => uSm2_7.has n | _ => true) = true := by decide")
write_mod("USmall", ["OddSieveCore"], "\n".join(usm_lines))
w0.append("USmall")

# Also C and B bucket SearchTrees (packed into light files, max ~4000 nodes or 25 buckets/file)
c_mod_of = {}  # (bd, ck, rc) -> mod
b_mod_of = {}  # (bd, bk, rb) -> mod

def pack_trees(prefix, items_dict, target_map):
    # items_dict: key -> list of (r, arr, def_name)
    created = []
    for key, entries in sorted(items_dict.items()):
        cur = []
        cur_sz = 0
        pi = 0
        def flush():
            nonlocal cur, cur_sz, pi
            if not cur: return
            mod = f"{prefix}_{'_'.join(map(str, key))}_{pi}"
            pi += 1
            created.append(mod)
            lines = []
            for r, arr, dname in cur:
                target_map[key + (r,)] = mod
                lines.append(f"def {dname} : SearchTree := {build_st(arr)}")
            write_mod(mod, ["OddSieveCore"], "\n".join(lines))
            cur = []
            cur_sz = 0
        for r, arr, dname in sorted(entries):
            if cur and (cur_sz + len(arr) > 4000 or len(cur) >= 24):
                flush()
            cur.append((r, arr, dname))
            cur_sz += len(arr)
        flush()
    return created

c_entries = defaultdict(list)
for (bd, ck), d in C_BUCK.items():
    for r, arr in d.items():
        if arr:
            c_entries[(bd, ck)].append((r, arr, f"cT_{bd}_{ck}_{r}"))
w0.extend(pack_trees("CT", c_entries, c_mod_of))

b_entries = defaultdict(list)
for (bd, bk), d in B_BUCK.items():
    for r, arr in d.items():
        if arr:
            b_entries[(bd, bk)].append((r, arr, f"bT_{bd}_{bk}_{r}"))
w0.extend(pack_trees("BT", b_entries, b_mod_of))

add_wave("W0_trees", "light", w0)

# ---------------------------------------------------------------------------
# Wave 1: Dispatchers (OSqOrb*, ONsOrb*, OSqAll, ONsAll, CSqRoots, CTAll, BTAll)
#         + C/B bm masks & KeyListTrees (packed when sparse)
#         + Case 1 & Case 2 root masks & sumCerts
#         + A bitmasks (AFwd, ARev, AEm2)
# ---------------------------------------------------------------------------
w1 = []
for orb in range(5):
    rs = [r for r in O_sq_keys if orbit15(r) == orb]
    if rs:
        lines = [f"def oSqOrb{orb} : Nat → SearchTree"] + [f"  | {r} => oSq{r}" for r in rs] + ["  | _ => SearchTree.empty"]
        write_mod(f"OSqOrb{orb}", [f"OSq{r}" for r in rs], "\n".join(lines))
        w1.append(f"OSqOrb{orb}")
    rs_ns = [r for r in O_ns_keys if orbit15(r) == orb]
    lines = [f"def oNsOrb{orb} : Nat → SearchTree"] + [f"  | {r} => oNs{r}" for r in rs_ns] + ["  | _ => SearchTree.empty"]
    write_mod(f"ONsOrb{orb}", ons_orb_mods[orb], "\n".join(lines))
    w1.append(f"ONsOrb{orb}")

write_mod("CSqRoots", [f"CSqR{i}" for i in range(4)],
          f"def cSqRoots : SearchTree := SearchTree.node {rm1} (SearchTree.node {rm0} cSqR0 cSqR1) (SearchTree.node {rm2} cSqR2 cSqR3)")
w1.append("CSqRoots")

# OSqAll / ONsAll (only used by coverage waves)
osq_mem_thm = (
    f"\ntheorem oSqAll_has_mem {{r n : Nat}} (h : (oSqAll r).has n = true) : r ∈ [{','.join(map(str, O_sq_keys))}] := by\n"
    "  unfold oSqAll at h\n  split at h\n"
    + "  · decide\n" * len(O_sq_keys)
    + "  · exact False.elim (Bool.false_ne_true h)\n"
)
write_mod("OSqAll", [f"OSq{r}" for r in O_sq_keys],
          "def oSqAll : Nat → SearchTree\n" + "".join(f"  | {r} => oSq{r}\n" for r in O_sq_keys) + "  | _ => SearchTree.empty" + osq_mem_thm)
w1.append("OSqAll")

ons_mem_thm = (
    f"\ntheorem oNsAll_has_mem {{r n : Nat}} (h : (oNsAll r).has n = true) : r ∈ [{','.join(map(str, O_ns_keys))}] := by\n"
    "  unfold oNsAll at h\n  split at h\n"
    + "  · decide\n" * len(O_ns_keys)
    + "  · exact False.elim (Bool.false_ne_true h)\n"
)
write_mod("ONsAll", [f"ONsO{orb}_{j}" for orb in range(5) for j in range(len(ons_orb_mods[orb]))],
          "def oNsAll : Nat → SearchTree\n" + "".join(f"  | {r} => oNs{r}\n" for r in O_ns_keys) + "  | _ => SearchTree.empty\ndef oNsCov (n : Nat) : Bool := (oNsAll (n % 240)).has n" + ons_mem_thm)
w1.append("ONsAll")

# CSqAll & CNsAll (used by family coverage)
csq_mods = sorted({c_mod_of[(bd, 0, r)] for bd in range(3) for r in C_BUCK[(bd, 0)] if C_BUCK[(bd, 0)][r]})
lines = ["def cSqBand : Nat → Nat → SearchTree"]
for bd in range(3):
    for r in sorted(C_BUCK[(bd, 0)]):
        if C_BUCK[(bd, 0)][r]:
            lines.append(f"  | {bd}, {r} => cT_{bd}_0_{r}")
lines.append("  | _, _ => SearchTree.empty")
write_mod("CSqBand", csq_mods, "\n".join(lines))
w1.append("CSqBand")

cns_mods = sorted({c_mod_of[(bd, 1, r)] for bd in range(3) for r in C_BUCK[(bd, 1)] if C_BUCK[(bd, 1)][r]})
lines = ["def cNsBand : Nat → Nat → SearchTree"]
for bd in range(3):
    for r in sorted(C_BUCK[(bd, 1)]):
        if C_BUCK[(bd, 1)][r]:
            lines.append(f"  | {bd}, {r} => cT_{bd}_1_{r}")
lines.append("  | _, _ => SearchTree.empty")
write_mod("CNsBand", cns_mods, "\n".join(lines))
w1.append("CNsBand")

# B/C bm masks & KeyListTrees (pack sparse ones, 1-per-file if >= 400 elements, else up to 4 per file / sum <= 1000)
BM_C_VAL = {}
KLT_C_MAP = {}
BM_C_MOD = {}
BM_B_VAL = {}
KLT_B_MAP = {}
BM_B_MOD = {}

def make_bm_klt(arr, modM):
    bm = 0
    mp = defaultdict(list)
    for x in arr:
        r = x % modM
        bm |= 1 << r
        mp[r].append(x)
    items = sorted((r, sorted(vs)) for r, vs in mp.items())
    return bm, dict(mp), items

def emit_bm_group(prefix, keys_set, buck_dict, src_mod_of, bm_val, klt_map, bm_mod):
    # Separate large and small
    large = []
    small = []
    for k in sorted(keys_set):
        arr = buck_dict[(k[0], k[1])][k[2]]
        if len(arr) >= 400:
            large.append((k, arr))
        else:
            small.append((k, arr))
    # Pack small up to 4 per file (keeps each BM pack <= 1 MB so diff chunk imports stay lean)
    groups = [[item] for item in large]
    cur = []
    cur_sz = 0
    for item in small:
        if cur and (len(cur) >= 4 or cur_sz + len(item[1]) > 1000):
            groups.append(cur); cur = []; cur_sz = 0
        cur.append(item); cur_sz += len(item[1])
    if cur: groups.append(cur)

    for gi, grp in enumerate(groups):
        if len(grp) == 1:
            bd, kk, r = grp[0][0]
            mod = f"{prefix}_{bd}_{kk}_{r}"
        else:
            mod = f"{prefix}P_{gi}"
        w1.append(mod)
        imps = sorted({src_mod_of[k] for k, _ in grp})
        lines = []
        for k, arr in grp:
            bd, kk, r = k
            tag = f"{bd}_{kk}_{r}"
            bm, mp, items = make_bm_klt(arr, M)
            bm_val[k] = bm
            klt_map[k] = mp
            bm_mod[k] = mod
            tname = f"{'c' if prefix == 'BmC' else 'b'}T_{tag}"
            bname = f"{'bmC' if prefix == 'BmC' else 'bmB'}_{tag}"
            kname = f"{'kC' if prefix == 'BmC' else 'kB'}_{tag}"
            hname = f"{'hbC' if prefix == 'BmC' else 'hbB'}_{tag}"
            lines.append(f"def {bname} : Nat := {hex_tree_int(bm)}")
            lines.append(f"def {kname} : KeyListTree := {build_klt(items)}")
            if len(arr) <= BUCK_STEP:
                lines.append(f"theorem {hname} : bucketOKList {M} {bname} {kname} {tname}.values = true := by decide")
            else:
                nch = (len(arr) + BUCK_STEP - 1) // BUCK_STEP
                for ci in range(nch):
                    lines.append(f"private theorem {hname}_{ci} : bucketOKList {M} {bname} {kname} (({tname}.values.drop {ci * BUCK_STEP}).take {BUCK_STEP}) = true := by decide")
                lines.append(f"theorem {hname} : bucketOKList {M} {bname} {kname} {tname}.values = true := by")
                lines.append(f"  refine bucketOKList_of_chunks {BUCK_STEP} (by decide) {nch} (by decide) fun i hi => ?_")
                for ci in range(nch - 1):
                    lines.append(f"  by_cases h{ci} : i = {ci}\n  · subst h{ci}; exact {hname}_{ci}")
                lines.append(f"  have hl : i = {nch - 1} := by omega\n  subst hl; exact {hname}_{nch - 1}")
        write_mod(mod, imps, "\n".join(lines))

emit_bm_group("BmC", need_bm_C, C_BUCK, c_mod_of, BM_C_VAL, KLT_C_MAP, BM_C_MOD)
emit_bm_group("BmB", need_bm_B, B_BUCK, b_mod_of, BM_B_VAL, KLT_B_MAP, BM_B_MOD)

# A bitmasks (pack AEm2 up to 4 per file? No, 1 tiny file per (bd, ak, ra) for AEm2, AFwd, ARev!)
# Wait: packing AEm2 (64 KB each) by (bd, ak) saves ~100 files!
# AFwd & ARev (250 KB each) are 1 file per (bd, ak, ra) so diff chunks only import 1!
aem2_mod_of = {}
for bd in range(3):
    for ak in range(4):
        ras = sorted(ra for (b2, a2, ra) in all_A_any if b2 == bd and a2 == ak)
        if not ras: continue
        for i in range(0, len(ras), 5):
            grp = ras[i:i+5]
            mod = f"A2_{bd}_{ak}_{i//5}"
            w1.append(mod)
            lines = []
            for ra in grp:
                aem2_mod_of[(bd, ak, ra)] = mod
                lines.append(f"def aEm2_{bd}_{ak}_{ra} : Nat := {hex_tree_int(A_EM2[(bd, ak, ra)])}")
            write_mod(mod, ["OddSieveCore"], "\n".join(lines))

# For AFwd and ARev: emit 1 file per (bd, ak, ra)
for bd, ak, ra in sorted(all_A_fwd):
    mod = f"AF_{bd}_{ak}_{ra}"
    w1.append(mod)
    write_mod(mod, ["OddSieveCore"], f"def aEm_{bd}_{ak}_{ra} : Nat := {hex_tree_int(A_EM[(bd, ak, ra)])}")

for bd, ak, ra in sorted(all_A_rev):
    mod = f"AR_{bd}_{ak}_{ra}"
    w1.append(mod)
    write_mod(mod, ["OddSieveCore"], f"def aEmR_{bd}_{ak}_{ra} : Nat := {hex_tree_int(A_EMREV[(bd, ak, ra)])}")

add_wave("W1_disp_and_masks", "light", w1)

# ---------------------------------------------------------------------------
# Wave 2: A oracle definitions (AO_{bd}_{ak}_{ra}) + Case 1/2 masks +
#         A shift verification (AShk*) + A subset/union verification +
#         Band splits (BSplit*) + Subgroup checks (Sub*) +
#         Family coverage (Fam*) + O_sq/O_ns coverage (CovSq*, CovNs*)
# ---------------------------------------------------------------------------
w2 = []

# Pack A oracles by (bd, ak, orb) so each diff chunk only loads 1 orbit + 1 A2 pack!
ao_mod_of = {}
for bd in range(3):
    for ak in range(4):
        for orb in range(5):
            ras = sorted(ra for (b2, a2, ra) in all_A_any if b2 == bd and a2 == ak and orbit15(ra) == orb)
            if not ras: continue
            mod = f"AO_{bd}_{ak}_{orb}"
            w2.append(mod)
            imps = sorted({aem2_mod_of[(bd, ak, ra)] for ra in ras})
            if ak in (0, 1):
                imps.append(f"OSqOrb{orb}")
            elif ak == 2:
                imps.append(f"ONsOrb{orb}")
            else:
                if any(orbit15(r) == orb for r in O_sq_keys):
                    imps.append(f"OSqOrb{orb}")
                imps.append(f"ONsOrb{orb}")
            lines = []
            for ra in ras:
                ao_mod_of[(bd, ak, ra)] = mod
                if ak in (0, 1):
                    lines.append(f"def aFast_{bd}_{ak}_{ra} (n : Nat) : Bool := aOraclePar {M2} aEm2_{bd}_{ak}_{ra} {ak} oSqOrb{orb} n")
                elif ak == 2:
                    lines.append(f"def aFast_{bd}_{ak}_{ra} (n : Nat) : Bool := aOraclePar {M2} aEm2_{bd}_{ak}_{ra} 2 oNsOrb{orb} n")
                else:
                    sq_fn = f"oSqOrb{orb}" if any(orbit15(r) == orb for r in O_sq_keys) else "(fun _ => SearchTree.empty)"
                    lines.append(f"def aFast_{bd}_{ak}_{ra} (n : Nat) : Bool := aOracleAll {M2} aEm2_{bd}_{ak}_{ra} {sq_fn} oNsOrb{orb} n")
            write_mod(mod, imps, "\n".join(lines))

# A shift verification for base ak in {0, 1, 2}
# Group (bd, bak, ra, ru, slice) checks so each file has <= SHIFT_CHECKS_FILE bit-tests
sh_thms = defaultdict(list)  # (bd, bak, ra, ru) -> list of (mod, thm, st, ln)
sh_mods = []
for bd in range(3):
    lo = 0 if bd == 0 else AHI[bd - 1]
    hi = AHI[bd]
    for bak in (0, 1, 2):
        par = bak if bak in (0, 1) else 2
        src = O_sq if bak in (0, 1) else O_ns
        for ra in sorted(A_BASE_RAS[bak]):
            if (bd, bak, ra) not in all_A_any: continue
            chk_f = (bd, bak, ra) in all_A_fwd
            chk_r = (bd, bak, ra) in all_A_rev
            orb = orbit15(ra)
            rus = [ru for ru in sorted(src.keys()) if orbit15(ru) == orb and
                   any(((ru << v) % W == ra) and (par == 2 or v % 2 == par) for v in range(4, 65))]
            # Count exact active shifts per (ru) and pack multiple ru slices into 1 file
            cur_tasks = []  # (ru, vs, ci, nch, st, ln, n_checks)
            cur_chk = 0
            fi_idx = 0
            def flush_sh():
                global cur_tasks, cur_chk, fi_idx
                if not cur_tasks: return
                mod = f"ASh_{bd}_{bak}_{ra}_{fi_idx}"
                fi_idx += 1
                w2.append(mod)
                sh_mods.append(mod)
                imps = [aem2_mod_of[(bd, bak, ra)]]
                if chk_f: imps.append(f"AF_{bd}_{bak}_{ra}")
                if chk_r: imps.append(f"AR_{bd}_{bak}_{ra}")
                for ru, *_ in cur_tasks:
                    imps.append(f"OSq{ru}" if bak in (0, 1) else ons_mod_of[ru])
                imps = sorted(set(imps))
                em_arg = f"aEm_{bd}_{bak}_{ra}" if chk_f else "0"
                emr_arg = f"aEmR_{bd}_{bak}_{ra}" if chk_r else "0"
                cf_s = "true" if chk_f else "false"
                cr_s = "true" if chk_r else "false"
                lines = []
                for ru, ci, nch, st, ln in cur_tasks:
                    tname = f"oSq{ru}" if bak in (0, 1) else f"oNs{ru}"
                    thm = f"hASh_{bd}_{bak}_{ra}_{ru}_{ci}"
                    sh_thms[(bd, bak, ra, ru)].append((mod, thm, ci, nch, st, ln))
                    xs_expr = f"{tname}.values" if nch == 1 else f"(({tname}.values.drop {st}).take {ln})"
                    lines.append(f"theorem {thm} : shiftsInBandOK {M} {M2} {em_arg} aEm2_{bd}_{bak}_{ra} {emr_arg} {cf_s} {cr_s} {lo} {hi} (shiftsFor {ru} {ra} {par}) {xs_expr} = true := by decide")
                write_mod(mod, imps, "\n".join(lines))
                cur_tasks = []
                cur_chk = 0

            # Weight: each active bit-test counts (1 + chk_f + chk_r), aim <= SHIFT_CHECKS_FILE * 2
            wt = 1 + (1 if chk_f else 0) + (1 if chk_r else 0)
            limit = max(1200, (SHIFT_CHECKS_FILE * 2) // wt)
            for ru in rus:
                vs = [v for v in range(4, 65) if ((ru << v) % W == ra) and (par == 2 or v % 2 == par)]
                xs = src[ru]
                # Count hits per slice of 2000
                step = 2000 if len(xs) > 2000 else max(1, len(xs))
                nch = (len(xs) + step - 1) // step
                for ci in range(nch):
                    st = ci * step
                    ln = step
                    cnt = 0
                    for u in xs[st:st+ln]:
                        for v in vs:
                            a = u << v
                            if a >= hi: break
                            if a >= lo: cnt += 1
                    if cur_tasks and (cur_chk + cnt > limit or len(cur_tasks) >= 8):
                        flush_sh()
                    cur_tasks.append((ru, ci, nch, st, ln))
                    cur_chk += cnt
            flush_sh()

# A subset & union proofs (band monotone & AAll)
a_sub_lines = []
a_sub_imps = set()
for bd in (1, 2):
    for bak in (0, 1, 2):
        for ra in sorted(A_BASE_RAS[bak]):
            if (bd, bak, ra) in all_A_any:
                a_sub_imps.add(aem2_mod_of[(bd - 1, bak, ra)])
                a_sub_imps.add(aem2_mod_of[(bd, bak, ra)])
                a_sub_lines.append(f"theorem hA2Sub_{bd}_{bak}_{ra} : (aEm2_{bd-1}_{bak}_{ra} &&& aEm2_{bd}_{bak}_{ra}) = aEm2_{bd-1}_{bak}_{ra} := by decide")
            if (bd, bak, ra) in all_A_fwd:
                a_sub_imps.add(f"AF_{bd-1}_{bak}_{ra}"); a_sub_imps.add(f"AF_{bd}_{bak}_{ra}")
                a_sub_lines.append(f"theorem hAFSub_{bd}_{bak}_{ra} : (aEm_{bd-1}_{bak}_{ra} &&& aEm_{bd}_{bak}_{ra}) = aEm_{bd-1}_{bak}_{ra} := by decide")
            if (bd, bak, ra) in all_A_rev:
                a_sub_imps.add(f"AR_{bd-1}_{bak}_{ra}"); a_sub_imps.add(f"AR_{bd}_{bak}_{ra}")
                a_sub_lines.append(f"theorem hARSub_{bd}_{bak}_{ra} : (aEmR_{bd-1}_{bak}_{ra} &&& aEmR_{bd}_{bak}_{ra}) = aEmR_{bd-1}_{bak}_{ra} := by decide")
for bd in range(3):
    for ra in sorted(A_BASE_RAS[3]):
        if (bd, 3, ra) in all_A_any:
            for bak in (0, 1, 2):
                if ra in A_BASE_RAS[bak]:
                    a_sub_imps.add(aem2_mod_of[(bd, bak, ra)]); a_sub_imps.add(aem2_mod_of[(bd, 3, ra)])
                    a_sub_lines.append(f"theorem hA2Uni_{bd}_{bak}_{ra} : (aEm2_{bd}_{bak}_{ra} &&& aEm2_{bd}_3_{ra}) = aEm2_{bd}_{bak}_{ra} := by decide")
        if (bd, 3, ra) in all_A_fwd:
            for bak in (0, 1, 2):
                if ra in A_BASE_RAS[bak]:
                    a_sub_imps.add(f"AF_{bd}_{bak}_{ra}"); a_sub_imps.add(f"AF_{bd}_3_{ra}")
                    a_sub_lines.append(f"theorem hAFUni_{bd}_{bak}_{ra} : (aEm_{bd}_{bak}_{ra} &&& aEm_{bd}_3_{ra}) = aEm_{bd}_{bak}_{ra} := by decide")
        if (bd, 3, ra) in all_A_rev:
            for bak in (0, 1, 2):
                if ra in A_BASE_RAS[bak]:
                    a_sub_imps.add(f"AR_{bd}_{bak}_{ra}"); a_sub_imps.add(f"AR_{bd}_3_{ra}")
                    a_sub_lines.append(f"theorem hARUni_{bd}_{bak}_{ra} : (aEmR_{bd}_{bak}_{ra} &&& aEmR_{bd}_3_{ra}) = aEmR_{bd}_{bak}_{ra} := by decide")
# Split ASub into 6 files by (bd, kind) so none imports 200 masks at once
asub_mods = []
for i in range(0, len(a_sub_lines), 30):
    grp = a_sub_lines[i:i+30]
    mod = f"ASub_{i//30}"
    asub_mods.append(mod); w2.append(mod)
    imps = set()
    for ln in grp:
        for m in re.findall(r"aEm2_(\d+)_(\d+)_(\d+)", ln):
            imps.add(aem2_mod_of[(int(m[0]), int(m[1]), int(m[2]))])
        for m in re.findall(r"aEm_(\d+)_(\d+)_(\d+)", ln):
            imps.add(f"AF_{m[0]}_{m[1]}_{m[2]}")
        for m in re.findall(r"aEmR_(\d+)_(\d+)_(\d+)", ln):
            imps.add(f"AR_{m[0]}_{m[1]}_{m[2]}")
    write_mod(mod, sorted(imps), "\n".join(grp))

# Band split verification: O_sq -> B_sq[bd], O_ns -> B_ns[bd]
bsplit_mods = []
bsplit_mod_of = {}
bsplit_tasks = []  # (is_sq, bd, r)
for bd in range(3):
    for r in O_sq_keys: bsplit_tasks.append((True, bd, r))
    for r in O_ns_keys: bsplit_tasks.append((False, bd, r))
cur = []; cur_sz = 0; bi_idx = 0
def flush_bsplit():
    global cur, cur_sz, bi_idx
    if not cur: return
    mod = f"BSplit_{bi_idx}"; bi_idx += 1
    bsplit_mods.append(mod); w2.append(mod)
    imps = set(); lines = []
    for is_sq, bd, r in cur:
        imps.add(f"OSq{r}" if is_sq else ons_mod_of[r])
        src_name = f"oSq{r}" if is_sq else f"oNs{r}"
        bk = 0 if is_sq else 1
        bsplit_mod_of[(bk, bd, r)] = mod
        if B_BUCK[(bd, bk)].get(r):
            imps.add(b_mod_of[(bd, bk, r)])
            dst_name = f"bT_{bd}_{bk}_{r}"
        else:
            dst_name = "SearchTree.empty"
        lines.append(f"theorem hBS_{bk}_{bd}_{r} : bandSplitOK {BLO[bd]} {CHI[bd]} {dst_name} {src_name}.values = true := by decide")
    write_mod(mod, sorted(imps), "\n".join(lines))
    cur = []; cur_sz = 0
for task in bsplit_tasks:
    is_sq, bd, r = task
    sz = len(O_sq[r] if is_sq else O_ns[r])
    if cur and (cur_sz + sz > 12000 or len(cur) >= 24):
        flush_bsplit()
    cur.append(task); cur_sz += sz
flush_bsplit()

# Subgroup witness verification: Sub178, Sub14, Sub138
def emit_subgroup(mod, is_good_def, bad_small, src_kind, dst_kind, is_C, res_list, bad_trees):
    lines = [
        is_good_def,
        f"def badSm_{mod} : List Nat := [{','.join(map(str, bad_small))}]",
        f"theorem hBadSm_{mod} : badSm_{mod}.all (fun p => decide (0 < p) && !isG_{mod} p) = true := by decide",
    ]
    imps = set()
    for bd in range(3):
        for r in res_list:
            src_arr = (C_BUCK if is_C else B_BUCK)[(bd, src_kind)].get(r)
            if not src_arr: continue
            imps.add((c_mod_of if is_C else b_mod_of)[(bd, src_kind, r)])
            sname = f"{'c' if is_C else 'b'}T_{bd}_{src_kind}_{r}"
            dst_arr = (C_BUCK if is_C else B_BUCK)[(bd, dst_kind)].get(r)
            if dst_arr:
                imps.add((c_mod_of if is_C else b_mod_of)[(bd, dst_kind, r)])
                dname = f"{'c' if is_C else 'b'}T_{bd}_{dst_kind}_{r}"
            else:
                dname = "SearchTree.empty"
            bt = bad_trees.get((bd, r), [])
            bt_name = "KeyTree.empty"
            if bt:
                bt_name = f"bt_{mod}_{bd}_{r}"
                lines.append(f"private def {bt_name} : KeyTree := {build_kt(bt)}")
            lines.append(f"theorem h{mod}_{bd}_{r} : coverSubgroup isG_{mod} badSm_{mod} {bt_name} {dname} {sname}.values = true := by decide")
    write_mod(mod, sorted(imps) if imps else ["OddSieveCore"], "\n".join(lines))
    w2.append(mod)

res_178 = [r for r in range(1, W, 2) if r % 16 in (1, 9) and r % 3 != 0 and r % 5 != 0]
res_14 = [r for r in range(1, W, 2) if r % 16 in (1, 9) and r % 4 == 1 and r % 3 != 0]
res_138 = [r for r in range(1, W, 2) if r % 16 in (1, 9) and r % 8 in (1, 3) and r % 5 != 0]
emit_subgroup("Sub178", "def isG_Sub178 (d : Nat) : Bool := decide (d % 8 = 1 ∨ d % 8 = 7)", BAD_SMALL_178, 1, 2, False, res_178, bad178_trees)
emit_subgroup("Sub14", "def isG_Sub14 (d : Nat) : Bool := decide (d % 4 = 1)", BAD_SMALL_14, 1, 2, True, res_14, bad14_trees)
emit_subgroup("Sub138", "def isG_Sub138 (d : Nat) : Bool := decide (d % 8 = 1 ∨ d % 8 = 3)", BAD_SMALL_138, 1, 3, True, res_138, bad138_trees)

# Family coverage (6 sq + 71 ns)
fam_slices = [[] for _ in range(len(FAMILIES))]
fam_mods = []
sb_sq, sb_ns = [], []
sb_sq_n = sb_ns_n = 0
fs_idx = 0
def flush_fam(is_sq, batch):
    global fs_idx
    if not batch: return
    mod = f"Fam{'S' if is_sq else 'N'}_{fs_idx}"; fs_idx += 1
    fam_mods.append(mod); w2.append(mod)
    imps = ["CSqBand", "CSqRoots"] if is_sq else ["CNsBand"]
    lines = []
    for fi, st, ln in batch:
        y, z, w, u, t, xlo, xhi = FAMILIES[fi]
        thm = f"hFam_{fi}_{st}"
        fam_slices[fi].append((thm, st, ln))
        if is_sq:
            lines.append(f"theorem {thm} : oddFamilySqSliceOK cSqBand cSqRoots {z} {u} {xlo} {xhi} {st} {ln} = true := by decide")
        else:
            lines.append(f"theorem {thm} : oddFamilyNSSliceOK cNsBand {y} {z} {w} {u} {t} {xlo} {xhi} {st} {ln} = true := by decide")
    write_mod(mod, imps, "\n".join(lines))

for fi, (y, z, w, u, t, xlo, xhi) in enumerate(FAMILIES):
    is_sq = (y == 1 and w == 1 and t == 1)
    cnt = (xhi - xlo) // 2 + 1
    st = 0
    while st < cnt:
        ln = min(FAM_SLICE, cnt - st)
        if is_sq:
            if sb_sq and sb_sq_n + ln > FAM_SLICE:
                flush_fam(True, sb_sq); sb_sq = []; sb_sq_n = 0
            sb_sq.append((fi, st, ln)); sb_sq_n += ln
        else:
            if sb_ns and sb_ns_n + ln > FAM_SLICE:
                flush_fam(False, sb_ns); sb_ns = []; sb_ns_n = 0
            sb_ns.append((fi, st, ln)); sb_ns_n += ln
        st += ln
flush_fam(True, sb_sq); flush_fam(False, sb_ns)

# O_sq coverage (63,087 tuples): v=1 u-slices + v=3..SQ_B3 ranges
covsq_v1 = []
u_tot = SQ_B2 // 2 + 1
ust = 0
while ust < u_tot:
    uln = min(4000, u_tot - ust)
    covsq_v1.append((ust, uln))
    ust += uln
covsq_v3 = []
cur_vs = 3; cur_vc = 0
for v in range(3, SQ_B3 + 1, 2):
    c = (iroot_floor_strict(XMAX // (v ** 3) + 1, 2) + 1) // 2
    if cur_vc > 0 and cur_vc + c > 4000:
        covsq_v3.append((cur_vs, v - cur_vs))
        cur_vs = v; cur_vc = c
    else:
        cur_vc += c
covsq_v3.append((cur_vs, SQ_B3 + 1 - cur_vs))

covsq_mods = []
for i, (ust, uln) in enumerate(covsq_v1):
    mod = f"CovSq1_{i}"; covsq_mods.append(mod); w2.append(mod)
    write_mod(mod, ["OSqAll"], f"theorem hCovSq1_{i} : sqRootSliceAt oSqAll sieveOddXMAX 1 {ust} {uln} = true := by decide")
for i, (vst, vln) in enumerate(covsq_v3):
    mod = f"CovSq3_{i}"; covsq_mods.append(mod); w2.append(mod)
    write_mod(mod, ["OSqAll"],
              f"theorem hCovSq3_{i} : (List.range' {vst} {vln}).all (fun v => if v % 2 = 1 then extendSqU oSqAll sieveOddXMAX (v ^ 3) {SQ_B2//2 + 1} 1 else true) = true := by decide")

# O_ns coverage (131,984 tuples): fast_cover_odd_ns
def count_ns_xy(x, y):
    if x % 2 == 0 or y % 2 == 0: return 0
    p2 = (x ** 4) * (y ** 5)
    if p2 >= ODD_B: return 0
    cnt = 0; w0_v = 3 if y == 1 else 1
    for z in range(1, RB6 + 1, 2):
        p3 = p2 * (z ** 6)
        if p3 >= ODD_B: break
        for w in range(w0_v, RB7 + 1, 2):
            if p3 * (w ** 7) >= ODD_B: break
            cnt += 1
    return cnt

def count_ns_at(x):
    if x % 2 == 0: return 0
    p1 = x ** 4
    if p1 >= ODD_B: return 0
    cnt = 0
    for y in range(1, RB5 + 1, 2):
        p2 = p1 * (y ** 5)
        if p2 >= ODD_B: break
        w0_v = 3 if y == 1 else 1
        for z in range(1, RB6 + 1, 2):
            p3 = p2 * (z ** 6)
            if p3 >= ODD_B: break
            for w in range(w0_v, RB7 + 1, 2):
                if p3 * (w ** 7) >= ODD_B: break
                cnt += 1
    return cnt

covns_mods = []
ns_small_ranges = {}
tot_ns_tuples = 0
for x in range(1, T_NS_SPLIT, 2):
    ranges = []; cur_st = 0; cur_c = 0
    for y in range(RB5 + 1):
        c = count_ns_xy(x, y)
        tot_ns_tuples += c
        if cur_c > 0 and (cur_c + c > COV_TARGET or y - cur_st >= COV_MAX_SPAN):
            ranges.append((cur_st, y - cur_st)); cur_st = y; cur_c = c
        else:
            cur_c += c
    ranges.append((cur_st, RB5 + 1 - cur_st))
    ns_small_ranges[x] = ranges
    for idx, (st, ln) in enumerate(ranges):
        mod = f"CovNsX{x}_{idx}"; covns_mods.append(mod); w2.append(mod)
        write_mod(mod, ["CovNsCore"],
                  f"theorem hCovNsX{x}_{idx} : (List.range' {st} {ln}).all (fun y => (fastOddNS_XY sieveOddB {RB6} {RB7} {x} y).all oNsOrSq) = true := by decide")

ns_large_ranges = []
cur_st = T_NS_SPLIT; cur_c = 0
for x in range(T_NS_SPLIT, RB4 + 1):
    c = count_ns_at(x)
    tot_ns_tuples += c
    if cur_c > 0 and (cur_c + c > COV_TARGET or x - cur_st >= COV_MAX_SPAN):
        ns_large_ranges.append((cur_st, x - cur_st)); cur_st = x; cur_c = c
    else:
        cur_c += c
ns_large_ranges.append((cur_st, RB4 + 1 - cur_st))
for idx, (st, ln) in enumerate(ns_large_ranges):
    mod = f"CovNsL_{idx}"; covns_mods.append(mod); w2.append(mod)
    write_mod(mod, ["CovNsCore"],
              f"theorem hCovNsL_{idx} : (List.range' {st} {ln}).all (fun x => (fastOddNS_At sieveOddB {RB5} {RB6} {RB7} x).all oNsOrSq) = true := by decide")
assert tot_ns_tuples == 131984, f"Expected 131984 ns tuples, got {tot_ns_tuples}"

# Case 1 & Case 2 complete certificates!
def get_hits_mask(em, bm, shift, modM):
    maskM = (1 << modM) - 1
    rot = ((em >> shift) | ((em << (modM - shift)) & maskM)) if shift else em
    inter = bm & rot
    js = []
    while inter:
        lsb = inter & -inter
        js.append(lsb.bit_length() - 1)
        inter ^= lsb
    return js

em_c1 = 0
em_c2 = 0
for X in c_sq_roots_sorted:
    em_c1 |= 1 << (X % M_C1)
    em_c2 |= 1 << ((2 * X) % M_C2)
bm_e1, mp_e1, items_e1 = make_bm_klt(e_case1, M_C1)
c1_rows = []
c1_cop = 0
for u in u_sm1:
    js = get_hits_mask(em_c1, bm_e1, u % M_C1, M_C1)
    for j in js:
        for e in mp_e1[j]:
            if (u + e) in c_sq_roots:
                if math.gcd(u, e) == 1:
                    y = abs(u - e)
                    assert y % 5 == 0 and y % 25 != 0, f"Case1 counterexample: u={u} e={e} X={u+e} Y={y}"
                    c1_cop += 1
    c1_rows.append((u, js))
assert c1_cop == 1
c1_nch = (len(c_sq_roots_sorted) + BUCK_STEP - 1) // BUCK_STEP
c1_lines = [
    f"def emC1 : Nat := {hex_tree_int(em_c1)}",
    f"def bmE1 : Nat := {hex_tree_int(bm_e1)}",
    f"def kE1 : KeyListTree := {build_klt(items_e1)}",
    f"theorem hBmE1 : bucketOKList {M_C1} bmE1 kE1 eCase1.values = true := by decide",
]
for ci in range(c1_nch):
    c1_lines.append(f"private theorem hEmC1_{ci} : singleMaskOK {M_C1} emC1 ((cSqRoots.values.drop {ci*BUCK_STEP}).take {BUCK_STEP}) = true := by decide")
c1_lines.append(f"theorem hEmC1 : singleMaskOK {M_C1} emC1 cSqRoots.values = true := by")
c1_lines.append(f"  refine singleMaskOK_of_chunks {BUCK_STEP} (by decide) {c1_nch} (by decide) fun i hi => ?_")
for ci in range(c1_nch - 1):
    c1_lines.append(f"  by_cases h{ci} : i = {ci}\n  · subst h{ci}; exact hEmC1_{ci}")
c1_lines.append(f"  have hl : i = {c1_nch - 1} := by omega\n  subst hl; exact hEmC1_{c1_nch - 1}")
write_mod("Case1Base", ["CSqRoots", "USmall"], "\n".join(c1_lines))
w2.append("Case1Base")
c1_chunk_rows = 15
w2b_c1 = []
for ci in range(0, len(c1_rows), c1_chunk_rows):
    idx = ci // c1_chunk_rows
    part = c1_rows[ci:ci+c1_chunk_rows]
    cmod = f"Case1C_{idx}"
    w2b_c1.append(cmod)
    pitems = ",".join(f"({u},[{','.join(map(str, js))}])" for u, js in part)
    write_mod(cmod, ["Case1Base"], "\n".join([
        f"def rowsC1_{idx} : List (Nat × List Nat) := [{pitems}]",
        f"theorem hRowsC1_{idx} : allSumCertsListSkip5 {M_C1} emC1 bmE1 cSqRoots.has kE1 rowsC1_{idx} = true := by decide",
    ]))
c1_rlist = ",".join(f"rowsC1_{i}" for i in range(len(w2b_c1)))
c1_rfls = " | ".join("rfl" for _ in range(len(w2b_c1)))
c1_wrap = [
    "theorem hCase1 : ∀ u e, u ∈ uSm1.values → e ∈ eCase1.values → cSqRoots.has (u + e) = true → u.gcd e = 1 → absDiff u e % 5 = 0 ∧ absDiff u e % 25 ≠ 0 := by",
    "  intro u e hu he hX hg",
    f"  refine case1_no_sum_of_chunks (by decide) hBmE1 [{c1_rlist}] ?_ (by decide) hu he (mem_to_masked_single hEmC1 hX hX) hg",
    "  intro ch hc",
    "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc",
    f"  rcases hc with {c1_rfls}",
] + [f"  · exact hRowsC1_{i}" for i in range(len(w2b_c1))]
write_mod("Case1", ["Case1Base"] + w2b_c1, "\n".join(c1_wrap))

# Case 2 (split by r in {1, 3, 5, 7})
c2_lines = [f"def emC2 : Nat := {hex_tree_int(em_c2)}"]
for ci in range(c1_nch):
    c2_lines.append(f"private theorem hEmC2_{ci} : dblMaskOK {M_C2} emC2 ((cSqRoots.values.drop {ci*BUCK_STEP}).take {BUCK_STEP}) = true := by decide")
c2_lines.append(f"theorem hEmC2 : dblMaskOK {M_C2} emC2 cSqRoots.values = true := by")
c2_lines.append(f"  refine dblMaskOK_of_chunks {BUCK_STEP} (by decide) {c1_nch} (by decide) fun i hi => ?_")
for ci in range(c1_nch - 1):
    c2_lines.append(f"  by_cases h{ci} : i = {ci}\n  · subst h{ci}; exact hEmC2_{ci}")
c2_lines.append(f"  have hl : i = {c1_nch - 1} := by omega\n  subst hl; exact hEmC2_{c1_nch - 1}")

for r in (1, 3, 5, 7):
    arr = u_sm2_m8[r]
    bm_q, mp_q, items_q = make_bm_klt(arr, M_C2)
    rows = []
    for p in arr:
        js = get_hits_mask(em_c2, bm_q, p % M_C2, M_C2)
        for j in js:
            for q in mp_q[j]:
                s = p + q
                if s % 2 == 0 and (s // 2) in c_sq_roots:
                    assert math.gcd(p, q) != 1, f"Case2 counterexample: p={p} q={q} X={s//2}"
        rows.append((p, js))
    ritems = ",".join(f"({p},[{','.join(map(str, js))}])" for p, js in rows)
    c2_lines.append(f"def bmC2_{r} : Nat := {hex_tree_int(bm_q)}")
    c2_lines.append(f"def kC2_{r} : KeyListTree := {build_klt(items_q)}")
    c2_lines.append(f"theorem hBmC2_{r} : bucketOKList {M_C2} bmC2_{r} kC2_{r} uSm2_{r}.values = true := by decide")
    c2_lines.append(f"def rowsC2_{r} : List (Nat × List Nat) := [{ritems}]")
    c2_lines.append(f"theorem hRowsC2_{r} : allSumCertsList {M_C2} emC2 bmC2_{r} (dblRootOracle cSqRoots) kC2_{r} rowsC2_{r} = true := by decide")
    c2_lines.append(f"theorem hCase2_{r} : ∀ p q, p ∈ uSm2_{r}.values → q ∈ uSm2_{r}.values → ∀ X, p + q = 2 * X → cSqRoots.has X = true → p.gcd q ≠ 1 := fun p q hp hq X hX hhas => case2_no_sum_of_chunks (by decide) hBmC2_{r} [rowsC2_{r}] (fun ch hc => by simp at hc; subst hc; exact hRowsC2_{r}) (by decide) hp hq (hX ▸ dbl_mem_to_masked hEmC2 hhas)")
write_mod("Case2", ["CSqRoots", "USmall"], "\n".join(c2_lines))
w2.append("Case2")

add_wave("W1b_covns_core", "light", ["CovNsCore"])
add_wave("W2_cov_shifts_cases", "light", w2)
add_wave("W2b_case1_chunks", "light", w2b_c1)
add_wave("W2c_case1_wrap", "light", ["Case1"])

# ---------------------------------------------------------------------------
# Wave 3: Direct pairs (packed) + Masked diff chunks (packed, heavy!)
# ---------------------------------------------------------------------------
w3_dir = []
dp_thm_of = {}  # (bd, bi, rb, rc) -> (mod, thm)
# Group direct pairs by (bd, ak, ra)
dp_by_a = defaultdict(list)
for bd, bi, rb, rc, ra in direct_pairs:
    ak = BUCK_SPECS[bi][2]
    dp_by_a[(bd, ak, ra)].append((bd, bi, rb, rc, ra))

cur = []; cur_ops = 0; dp_idx = 0
def flush_dp():
    global cur, cur_ops, dp_idx
    if not cur: return
    mod = f"Dir_{dp_idx}"; dp_idx += 1
    w3_dir.append(mod)
    imps = set(); lines = []
    for bd, bi, rb, rc, ra in cur:
        ck, bk, ak = BUCK_SPECS[bi]
        # Double-check 0 coprime hits!
        aset = A_SET[(bd, ak, ra)]
        for b in B_BUCK[(bd, bk)][rb]:
            for c in C_BUCK[(bd, ck)][rc]:
                if b < c and (c - b) in aset:
                    assert math.gcd(b, c) != 1, f"COUNTEREXAMPLE direct: a={c-b} b={b} c={c}"
        imps.add(ao_mod_of[(bd, ak, ra)])
        imps.add(b_mod_of[(bd, bk, rb)])
        imps.add(c_mod_of[(bd, ck, rc)])
        thm = f"hDir_{bd}_{bi}_{rb}_{rc}"
        dp_thm_of[(bd, bi, rb, rc)] = (mod, thm)
        lines.append(f"theorem {thm} : diffRows aFast_{bd}_{ak}_{ra} bT_{bd}_{bk}_{rb}.values cT_{bd}_{ck}_{rc}.values = true := by decide")
    write_mod(mod, sorted(imps), "\n".join(lines))
    cur = []; cur_ops = 0

for key in sorted(dp_by_a.keys()):
    for item in dp_by_a[key]:
        bd, bi, rb, rc, ra = item
        ck, bk, ak = BUCK_SPECS[bi]
        ops = len(B_BUCK[(bd, bk)][rb]) * len(C_BUCK[(bd, ck)][rc])
        if cur and (cur_ops + ops > MAX_DIRECT_PAIRS_FILE or len(cur) >= MAX_DIRECT_MOD_PAIRS):
            flush_dp()
        cur.append(item); cur_ops += ops
flush_dp()
add_wave("W3a_direct", "light", w3_dir)

# Masked diff chunks: group by (bd, ak, ra, direction) so each chunk loads strictly 1 AF/AR mask!
t_mp = time.time()
mp_by_grp = defaultdict(list)
for bd, bi, rb, rc, ra, direction in masked_pairs:
    ak = BUCK_SPECS[bi][2]
    mp_by_grp[(bd, ak, ra, direction)].append((bd, bi, rb, rc))

w3_mp = []
mp_chunks_of = defaultdict(list)  # (bd, bi, rb, rc) -> list of (mod, rname, hname)
total_hits = 0
total_rows = 0
true_noncop = 0
mp_idx = 0

for (bd, ak, ra, direction) in sorted(mp_by_grp.keys()):
    em = A_EM[(bd, ak, ra)] if direction == "fwd" else A_EMREV[(bd, ak, ra)]
    aset = A_SET[(bd, ak, ra)]
    cur_blocks = []  # (bi, rb, rc, ci, rows_list)
    cur_rows = 0
    cur_hits = 0
    cur_bm_mods = set()

    def flush_mp():
        global cur_blocks, cur_rows, cur_hits, cur_bm_mods, mp_idx
        if not cur_blocks: return
        mod = f"Mp_{'F' if direction == 'fwd' else 'R'}_{mp_idx}"; mp_idx += 1
        w3_mp.append(mod)
        imps = {ao_mod_of[(bd, ak, ra)],
                f"AF_{bd}_{ak}_{ra}" if direction == "fwd" else f"AR_{bd}_{ak}_{ra}"}
        imps |= cur_bm_mods
        lines = []
        for bi, rb, rc, ci, rows in cur_blocks:
            ck, bk, _ = BUCK_SPECS[bi]
            tag = f"{bd}_{bi}_{rb}_{rc}_{ci}"
            rname = f"rM_{tag}"
            hname = f"hM_{tag}"
            mp_chunks_of[(bd, bi, rb, rc)].append((mod, rname, hname))
            items = ",".join(f"({x},[{','.join(map(str, js))}])" for x, js in rows)
            lines.append(f"def {rname} : List (Nat × List Nat) := [{items}]")
            if direction == "fwd":
                lines.append(f"theorem {hname} : allDiffCertsList {M} aEm_{bd}_{ak}_{ra} bmC_{bd}_{ck}_{rc} aFast_{bd}_{ak}_{ra} kC_{bd}_{ck}_{rc} {rname} = true := by decide")
            else:
                lines.append(f"theorem {hname} : allRevDiffCertsList {M} aEmR_{bd}_{ak}_{ra} bmB_{bd}_{bk}_{rb} aFast_{bd}_{ak}_{ra} kB_{bd}_{bk}_{rb} {rname} = true := by decide")
        write_mod(mod, sorted(imps), "\n".join(lines))
        cur_blocks = []; cur_rows = 0; cur_hits = 0; cur_bm_mods = set()

    for _, bi, rb, rc in sorted(mp_by_grp[(bd, ak, ra, direction)]):
        ck, bk, _ = BUCK_SPECS[bi]
        if direction == "fwd":
            row_arr = B_BUCK[(bd, bk)][rb]
            bm = BM_C_VAL[(bd, ck, rc)]
            kmp = KLT_C_MAP[(bd, ck, rc)]
            bm_m = BM_C_MOD[(bd, ck, rc)]
        else:
            row_arr = C_BUCK[(bd, ck)][rc]
            bm = BM_B_VAL[(bd, bk, rb)]
            kmp = KLT_B_MAP[(bd, bk, rb)]
            bm_m = BM_B_MOD[(bd, bk, rb)]
        ci = 0
        blk = []
        blk_hits = 0
        for x in row_arr:
            shift = (M - (x % M)) % M
            js = get_hits_mask(em, bm, shift, M)
            for j in js:
                for y in kmp[j]:
                    b_v, c_v = (x, y) if direction == "fwd" else (y, x)
                    if b_v < c_v and (c_v - b_v) in aset:
                        assert math.gcd(b_v, c_v) != 1, f"COUNTEREXAMPLE: a={c_v-b_v} b={b_v} c={c_v}"
                        true_noncop += 1
            total_hits += len(js)
            total_rows += 1
            # Check if adding to current file overflows
            new_bm = 0 if bm_m in cur_bm_mods else 1
            if blk and (cur_hits + blk_hits + len(js) > MAX_HITS_CHUNK or
                        cur_rows + len(blk) >= MAX_ROWS_CHUNK):
                cur_blocks.append((bi, rb, rc, ci, blk))
                cur_rows += len(blk); cur_hits += blk_hits; cur_bm_mods.add(bm_m)
                ci += 1; blk = []; blk_hits = 0
                flush_mp()
            blk.append((x, js))
            blk_hits += len(js)
        if blk:
            new_bm = 0 if bm_m in cur_bm_mods else 1
            if cur_blocks and (cur_hits + blk_hits > MAX_HITS_CHUNK or
                               cur_rows + len(blk) > MAX_ROWS_CHUNK or
                               len(cur_blocks) >= MAX_PACK_PAIRS or
                               len(cur_bm_mods) + new_bm > 4):
                flush_mp()
            cur_blocks.append((bi, rb, rc, ci, blk))
            cur_rows += len(blk); cur_hits += blk_hits; cur_bm_mods.add(bm_m)
    flush_mp()

print(f"Masked chunks: {len(w3_mp)}, rows={total_rows}, hits={total_hits}, true_noncop={true_noncop} ({time.time()-t_mp:.2f}s)", flush=True)
add_wave("W3b_masked", "heavy", w3_mp)

# ---------------------------------------------------------------------------
# Wave 4: Assembly modules (AOk, FamCov, CovSq, CovNs, BSAll, SieveB{bd}_{bi}_{r16})
# ---------------------------------------------------------------------------
w4 = []

# AOk: combine shift proofs + subset/union proofs into clean membership predicates
# Split into AOkBase (per (bd, bak)) and AOkAll
def a_pred_name(bd, ak):
    return f"APred_{bd}_{ak}"

aok_mods = []
# AOkBase_{bd}_{bak}.lean: proves ∀ v u, 4 ≤ v → v ≤ 64 → u % 2 = 1 → (par) → 2^v*u < AHI[bd] →
#   (O (u % 240)).has u = true → aFast_{bd}_{bak}_{ra} (2^v*u) = true (and masked/rev if needed)
for bd in range(3):
    for bak in (0, 1, 2):
        ras = sorted(ra for ra in A_BASE_RAS[bak] if (bd, bak, ra) in all_A_any)
        if not ras: continue
        mod = f"AOk_{bd}_{bak}"; aok_mods.append(mod); w4.append(mod)
        imps = {"OSqAll" if bak in (0, 1) else "ONsAll"} | (set(asub_mods) if bd > 0 else set())
        if bd > 0: imps.add(f"AOk_{bd-1}_{bak}")
        for ra in ras:
            imps.add(ao_mod_of[(bd, bak, ra)])
            if (bd, bak, ra) in all_A_fwd: imps.add(f"AF_{bd}_{bak}_{ra}")
            if (bd, bak, ra) in all_A_rev: imps.add(f"AR_{bd}_{bak}_{ra}")
            for ru in (O_sq_keys if bak in (0, 1) else O_ns_keys):
                if (bd, bak, ra, ru) in sh_thms:
                    for m, *_ in sh_thms[(bd, bak, ra, ru)]:
                        imps.add(m)
        src = O_sq if bak in (0, 1) else O_ns
        par = bak if bak in (0, 1) else 2
        lines = []
        oall = "oSqAll" if bak in (0, 1) else "oNsAll"
        for ra in ras:
            orb = orbit15(ra)
            oorb = f"oSqOrb{orb}" if bak in (0, 1) else f"oNsOrb{orb}"
            chk_f = (bd, bak, ra) in all_A_fwd
            chk_r = (bd, bak, ra) in all_A_rev
            # Collect exact rus
            rus = [ru for ru in sorted(src.keys()) if (bd, bak, ra, ru) in sh_thms]
            # Per-ru shift theorem
            for ru in rus:
                slices = sh_thms[(bd, bak, ra, ru)]
                tname = f"oSq{ru}" if bak in (0, 1) else f"oNs{ru}"
                em_arg = f"aEm_{bd}_{bak}_{ra}" if chk_f else "0"
                emr_arg = f"aEmR_{bd}_{bak}_{ra}" if chk_r else "0"
                cf_s = "true" if chk_f else "false"
                cr_s = "true" if chk_r else "false"
                lo = 0 if bd == 0 else AHI[bd - 1]
                hi = AHI[bd]
                if len(slices) == 1:
                    _, thm, _, _, _, _ = slices[0]
                    lines.append(f"private theorem sh_{bd}_{bak}_{ra}_{ru} : shiftsInBandOK {M} {M2} {em_arg} aEm2_{bd}_{bak}_{ra} {emr_arg} {cf_s} {cr_s} {lo} {hi} (shiftsFor {ru} {ra} {par}) {tname}.values = true := {thm}")
                else:
                    nch = slices[0][3]; step = slices[0][5]
                    lines.append(f"private theorem sh_{bd}_{bak}_{ra}_{ru} : shiftsInBandOK {M} {M2} {em_arg} aEm2_{bd}_{bak}_{ra} {emr_arg} {cf_s} {cr_s} {lo} {hi} (shiftsFor {ru} {ra} {par}) {tname}.values = true := by")
                    lines.append(f"  refine shiftsInBandOK_of_chunks {step} (by decide) {nch} (by decide) fun i hi => ?_")
                    for ci, (_, thm, _, _, _, _) in enumerate(slices[:-1]):
                        lines.append(f"  by_cases h{ci} : i = {ci}\n  · subst h{ci}; exact {thm}")
                    lines.append(f"  have hl : i = {len(slices)-1} := by omega\n  subst hl; exact {slices[-1][1]}")
            # Emit bit-membership lemma for (bd, bak, ra)
            # Returns: bitAtFast aEm2 ... = true ∧ (chk_f → bitAtFast aEm ... = true) ∧ (chk_r → bitAtFast aEmR ... = true)
            par_hyp = "" if par == 2 else f"(hpar : v % 2 = {par}) "
            res_parts = [f"bitAtFast aEm2_{bd}_{bak}_{ra} ((2 ^ v * u) % {M2}) = true"]
            if chk_f: res_parts.append(f"bitAtFast aEm_{bd}_{bak}_{ra} ((2 ^ v * u) % {M}) = true")
            if chk_r: res_parts.append(f"bitAtFast aEmR_{bd}_{bak}_{ra} (diffShift {M} (2 ^ v * u)) = true")
            lines.append(f"theorem hABit_{bd}_{bak}_{ra} {{v u : Nat}} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) {par_hyp}(hra : (2 ^ v * u) % 240 = {ra}) (hlt : 2 ^ v * u < {AHI[bd]}) (hu : ({oall} (u % 240)).has u = true) :")
            lines.append(f"    {' ∧ '.join(res_parts)} := by")
            if bd > 0:
                lines.append(f"  by_cases hprev : 2 ^ v * u < {AHI[bd-1]}")
                lines.append(f"  · have hp := hABit_{bd-1}_{bak}_{ra} hv4 hv64 {'hpar ' if par != 2 else ''}hra hprev hu")
                pf = (bd - 1, bak, ra) in all_A_fwd
                pr = (bd - 1, bak, ra) in all_A_rev
                p_a2 = "hp.1" if (pf or pr) else "hp"
                p_f = "hp.2.1" if pr else "hp.2"
                p_r = "hp.2.2" if pf else "hp.2"
                if chk_f and chk_r:
                    lines.append(f"    exact ⟨bitAtFast_of_and_eq hA2Sub_{bd}_{bak}_{ra} {p_a2}, bitAtFast_of_and_eq hAFSub_{bd}_{bak}_{ra} {p_f}, bitAtFast_of_and_eq hARSub_{bd}_{bak}_{ra} {p_r}⟩")
                elif chk_f:
                    lines.append(f"    exact ⟨bitAtFast_of_and_eq hA2Sub_{bd}_{bak}_{ra} {p_a2}, bitAtFast_of_and_eq hAFSub_{bd}_{bak}_{ra} {p_f}⟩")
                elif chk_r:
                    lines.append(f"    exact ⟨bitAtFast_of_and_eq hA2Sub_{bd}_{bak}_{ra} {p_a2}, bitAtFast_of_and_eq hARSub_{bd}_{bak}_{ra} {p_r}⟩")
                else:
                    lines.append(f"    exact bitAtFast_of_and_eq hA2Sub_{bd}_{bak}_{ra} {p_a2}")
                ind = "  "
            else:
                ind = "  "
            lines.append(f"{ind}have horb : orbit15 (u % 240) = {orb} := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl")
            lines.append(f"{ind}have hv_m := mem_shiftsFor (par := {par}) hv4 hv64 hra {'(Or.inl rfl)' if par == 2 else '(Or.inr hpar)'}")
            lines.append(f"{ind}have hne : (shiftsFor (u % 240) {ra} {par}).isEmpty = false := by cases hs : shiftsFor (u % 240) {ra} {par} with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl")
            all_k = O_sq_keys if bak in (0, 1) else O_ns_keys
            mem_thm = "oSqAll_has_mem" if bak in (0, 1) else "oNsAll_has_mem"
            lines.append(f"{ind}have hru : u % 240 ∈ [{','.join(map(str, rus))}] := by")
            lines.append(f"{ind}  have hchk : ([{','.join(map(str, all_k))}] : List Nat).all (fun r => if decide (orbit15 r = {orb}) && !(shiftsFor r {ra} {par}).isEmpty then decide (r ∈ [{','.join(map(str, rus))}]) else true) = true := by decide")
            lines.append(f"{ind}  have h1 := List.all_eq_true.mp hchk _ ({mem_thm} hu)")
            lines.append(f"{ind}  simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1")
            lines.append(f"{ind}  exact h1")
            lines.append(f"{ind}simp only [List.mem_cons, List.not_mem_nil, or_false] at hru")
            if len(rus) == 1:
                ru = rus[0]
                tname = f"oSq{ru}" if bak in (0, 1) else f"oNs{ru}"
                lines.append(f"{ind}rw [hru] at hu hv_m")
                lines.append(f"{ind}have hs := shiftsInBandOK_sound sh_{bd}_{bak}_{ra}_{ru} (SearchTree.has_sound {tname} u hu) hv_m {'(by omega)' if bd > 0 else '(Nat.zero_le _)'} hlt")
                if chk_f and chk_r: lines.append(f"{ind}exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩")
                elif chk_f: lines.append(f"{ind}exact ⟨hs.2.2, hs.1 rfl⟩")
                elif chk_r: lines.append(f"{ind}exact ⟨hs.2.2, hs.2.1 rfl⟩")
                else: lines.append(f"{ind}exact hs.2.2")
            else:
                lines.append(f"{ind}rcases hru with " + " | ".join(f"he_{i}" for i in range(len(rus))))
                for i, ru in enumerate(rus):
                    tname = f"oSq{ru}" if bak in (0, 1) else f"oNs{ru}"
                    lines.append(f"{ind}· rw [he_{i}] at hu hv_m")
                    lines.append(f"{ind}  have hs := shiftsInBandOK_sound sh_{bd}_{bak}_{ra}_{ru} (SearchTree.has_sound {tname} u hu) hv_m {'(by omega)' if bd > 0 else '(Nat.zero_le _)'} hlt")
                    if chk_f and chk_r: lines.append(f"{ind}  exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩")
                    elif chk_f: lines.append(f"{ind}  exact ⟨hs.2.2, hs.1 rfl⟩")
                    elif chk_r: lines.append(f"{ind}  exact ⟨hs.2.2, hs.2.1 rfl⟩")
                    else: lines.append(f"{ind}  exact hs.2.2")
        # Wait: add a tiny fast helper oSqOrb_eq / oNsOrb_eq? Done below in AOkWrap!
        write_mod(mod, sorted(imps), "\n".join(lines))

# Wait: make AOkWrap_{bd} (or put in a later wave W4b after AOk_{bd}_{bak} because AOk_2 depends on AOk_1 depends on AOk_0!)
# Let's emit W4a = AOk_0_*, W4b = AOk_1_*, W4c = AOk_2_*, plus FamCov, CovSq, CovNs, BSAll in W4a!
# Re-split aok_mods by bd!
w4_a = [m for m in aok_mods if m.startswith("AOk_0_")]
w4_b = [m for m in aok_mods if m.startswith("AOk_1_")]
w4_c = [m for m in aok_mods if m.startswith("AOk_2_")]

# FamCov.lean
lines = [
    "theorem oddFamiliesComplete {y z w u t xlo xhi x c : Nat}",
    "    (hf : (y, z, w, u, t, xlo, xhi) ∈ sieveOddFamilies)",
    "    (hxlo : xlo ≤ x) (hxhi : x ≤ xhi) (hx_odd : x % 2 = 1)",
    "    (hsf : sieveSqfree271 x = true) (hg : x.gcd (y * z * w * u * t) = 1)",
    "    (hc : c = x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9) :",
    "    (y = 1 ∧ w = 1 ∧ t = 1 ∧ (cSqBand (bandOfC c) (c % 240)).has c = true ∧ cSqRoots.has (x ^ 2 * z ^ 3 * u ^ 4) = true) ∨",
    "    (¬ (y = 1 ∧ w = 1 ∧ t = 1) ∧ (cNsBand (bandOfC c) (c % 240)).has c = true) := by",
    "  simp only [sieveOddFamilies, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hf",
    "  subst hc",
    "  rcases hf with " + " | ".join("⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩" for _ in FAMILIES),
]
for fi, (y, z, w, u, t, xlo, xhi) in enumerate(FAMILIES):
    is_sq = (y == 1 and w == 1 and t == 1)
    sls = fam_slices[fi]
    lines.append("  ·")
    for si, (thm, st, ln) in enumerate(sls[:-1]):
        lines.append(f"    by_cases hs{si} : (x - {xlo}) / 2 < {st + ln}")
        if is_sq:
            lines.append(f"    · have h := oddFamilySqSliceOK_complete {thm} (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩")
        else:
            lines.append(f"    · exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete {thm} (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩")
    thm, st, ln = sls[-1]
    if is_sq:
        lines.append(f"    have h := oddFamilySqSliceOK_complete {thm} (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩")
    else:
        lines.append(f"    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete {thm} (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩")
write_mod("FamCov", sorted(fam_mods), "\n".join(lines))
w4_a.append("FamCov")

# CovSq.lean
lines = [
    "theorem oddSqComplete {s u v : Nat} (hs : 0 < s) (hso : s % 2 = 1) (hle : s ≤ sieveOddXMAX)",
    "    (hu : 0 < u) (hv : 0 < v) (heq : s = u ^ 2 * v ^ 3) : (oSqAll ((s ^ 2) % 240)).has (s ^ 2) = true := by",
    f"  refine fast_cover_odd_sq (L := sieveOddXMAX) (B2 := {SQ_B2}) (B3 := {SQ_B3}) (by decide) ?_ ?_ (by decide) hs hso hle u v hu hv heq",
    "  · intro u huo hule",
    f"    have hule' : u ≤ {SQ_B2} := by",
    f"      by_cases h : u ≤ {SQ_B2}",
    "      · exact h",
    f"      · exact absurd (Nat.pow_le_pow_left (show {SQ_B2+1} ≤ u by omega) 2) (Nat.not_le_of_gt (Nat.lt_of_le_of_lt hule (by decide)))",
]
for i, (ust, uln) in enumerate(covsq_v1[:-1]):
    lines.append(f"    by_cases h{i} : u / 2 < {ust + uln}")
    lines.append(f"    · simpa using sqRootSliceAt_complete hCovSq1_{i} huo (by omega) (by omega) (by simpa using hule)")
lines.append(f"    simpa using sqRootSliceAt_complete hCovSq1_{len(covsq_v1)-1} huo (by omega) (by omega) (by simpa using hule)")
lines.append("  · intro v hv3 hvle hvo")
for i, (vst, vln) in enumerate(covsq_v3[:-1]):
    lines.append(f"    by_cases h{i} : v < {vst + vln}")
    lines.append(f"    · have h := List.all_eq_true.mp hCovSq3_{i} v (List.mem_range'_1.mpr (by omega)); simpa [hvo] using h")
lines.append(f"    have h := List.all_eq_true.mp hCovSq3_{len(covsq_v3)-1} v (List.mem_range'_1.mpr (by omega)); simpa [hvo] using h")
write_mod("CovSq", sorted(covsq_mods), "\n".join(lines))
w4_a.append("CovSq")

# CovNs.lean
lines = []
for x in range(1, T_NS_SPLIT, 2):
    rs = ns_small_ranges[x]
    lines.append(f"private theorem nsSm_{x} : ∀ y, y ≤ {RB5} → (fastOddNS_XY sieveOddB {RB6} {RB7} {x} y).all oNsOrSq = true := by")
    lines.append("  intro y hy")
    for idx, (st, ln) in enumerate(rs[:-1]):
        lines.append(f"  by_cases h{idx} : y < {st + ln}\n  · exact List.all_eq_true.mp hCovNsX{x}_{idx} y (List.mem_range'_1.mpr (by omega))")
    lines.append(f"  exact List.all_eq_true.mp hCovNsX{x}_{len(rs)-1} y (List.mem_range'_1.mpr (by omega))")
lines.append(f"private theorem nsSm : ∀ x, x < {T_NS_SPLIT} → x ≤ {RB4} → x % 2 = 1 → ∀ y, y ≤ {RB5} → y % 2 = 1 → (fastOddNS_XY sieveOddB {RB6} {RB7} x y).all oNsOrSq = true := by")
lines.append("  intro x ht _ hxo y hy _")
xs_o = list(range(1, T_NS_SPLIT, 2))
lines.append("  have hxc : " + " ∨ ".join(f"x = {x}" for x in xs_o) + " := by omega")
lines.append("  rcases hxc with " + " | ".join("rfl" for _ in xs_o))
for x in xs_o:
    lines.append(f"  · exact nsSm_{x} y hy")
lines.append(f"private theorem nsLg : ∀ x, {T_NS_SPLIT} ≤ x → x ≤ {RB4} → x % 2 = 1 → (fastOddNS_At sieveOddB {RB5} {RB6} {RB7} x).all oNsOrSq = true := by")
lines.append("  intro x ht hx _")
for idx, (st, ln) in enumerate(ns_large_ranges[:-1]):
    lines.append(f"  by_cases h{idx} : x < {st + ln}\n  · exact List.all_eq_true.mp hCovNsL_{idx} x (List.mem_range'_1.mpr (by omega))")
lines.append(f"  exact List.all_eq_true.mp hCovNsL_{len(ns_large_ranges)-1} x (List.mem_range'_1.mpr (by omega))")
lines.append("theorem oddNsComplete : ∀ n, ProductRep n → n % 2 = 1 → n < sieveOddB → (¬ ∃ s, n = s ^ 2) → (oNsAll (n % 240)).has n = true :=")
lines.append(f"  fun n hp ho hlt hns => oNsOrSq_sound (fast_cover_odd_ns_pred (T := {T_NS_SPLIT}) (B4 := {RB4}) (B5 := {RB5}) (B6 := {RB6}) (B7 := {RB7}) (by decide) (by decide) (by decide) (by decide) nsSm nsLg n hp ho hlt hns) hns")
write_mod("CovNs", sorted(covns_mods), "\n".join(lines))
w4_a.append("CovNs")

# AOrbEq.lean: fast lemmas oSqAll r = oSqOrb orb r when orbit15 r = orb, and same for oNsAll
lines = []
imps = [f"OSqOrb{o}" for o in range(5) if any(orbit15(r) == o for r in O_sq_keys)] + [f"ONsOrb{o}" for o in range(5)] + ["OSqAll", "ONsAll"]
for orb in range(5):
    orb_list = [r for r in range(240) if orbit15(r) == orb]
    orb_rs = ",".join(str(r) for r in orb_list)
    rfls = " | ".join(["rfl"] * len(orb_list))
    def _emit_orb_eq(kind):
        lines.append(f"theorem o{kind}OrbEq_{orb} {{r : Nat}} (hr : r < 240) (ho : orbit15 r = {orb}) : o{kind}All r = o{kind}Orb{orb} r := by")
        lines.append(f"  have h240 : (List.range 240).all (fun k => decide (orbit15 k ≠ {orb} ∨ k ∈ [{orb_rs}])) = true := by decide")
        lines.append("  have hm := of_decide_eq_true (List.all_eq_true.mp h240 r (List.mem_range.mpr hr))")
        lines.append("  rcases hm with hne | hmem")
        lines.append("  · exact absurd ho hne")
        lines.append("  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem")
        lines.append(f"    rcases hmem with {rfls} <;> rfl")
    rs = [r for r in O_sq_keys if orbit15(r) == orb]
    if rs:
        _emit_orb_eq("Sq")
    _emit_orb_eq("Ns")
# Also lemma: if (2^v * u) % 240 = ra and ra not in A_BASE_RAS[bak] -> False (for bak=0,1)
for bak in (0, 1):
    ok_ras = sorted(A_BASE_RAS[bak])
    lines.append(f"theorem aSq_ra_mem_{bak} {{v u : Nat}} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hp : v % 2 = {bak}) (hu : (oSqAll (u % 240)).has u = true) : (2 ^ v * u) % 240 ∈ [{','.join(map(str, ok_ras))}] := by")
    lines.append(f"  have hu_k : u % 240 ∈ [{','.join(map(str, O_sq_keys))}] := oSqAll_has_mem hu")
    lines.append(f"  have hchk : ([{','.join(map(str, O_sq_keys))}] : List Nat).all (fun ru => (List.range' 4 61).all (fun v => if v % 2 = {bak} then decide ((2 ^ v * ru) % 240 ∈ [{','.join(map(str, ok_ras))}]) else true)) = true := by decide")
    lines.append("  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk _ hu_k) v (List.mem_range'_1.mpr (by omega))")
    lines.append("  simp only [hp, ↓reduceIte, decide_eq_true_eq] at h1")
    lines.append("  rwa [← Nat.mul_mod_mod]")
write_mod("AOrbEq", imps, "\n".join(lines))
w4_a.append("AOrbEq")

# ADefs.lean: canonical predicates IsABand (bd ak ra a : Nat) : Prop (no heavy imports except OSqAll/ONsAll!)
lines = [
    "def IsASq (v u a : Nat) : Prop := 4 ≤ v ∧ v ≤ 64 ∧ v % 2 = 0 ∧ u % 2 = 1 ∧ a = 2 ^ v * u ∧ (oSqAll (u % 240)).has u = true",
    "def IsA2Sq (v u a : Nat) : Prop := 4 ≤ v ∧ v ≤ 64 ∧ v % 2 = 1 ∧ u % 2 = 1 ∧ a = 2 ^ v * u ∧ (oSqAll (u % 240)).has u = true",
    "def IsANs (v u a : Nat) : Prop := 4 ≤ v ∧ v ≤ 64 ∧ u % 2 = 1 ∧ a = 2 ^ v * u ∧ (oNsAll (u % 240)).has u = true",
    "def IsA (ak a : Nat) : Prop :=",
    "  match ak with",
    "  | 0 => ∃ v u, IsASq v u a",
    "  | 1 => ∃ v u, IsA2Sq v u a",
    "  | 2 => ∃ v u, IsANs v u a",
    "  | _ => ∃ v u, IsASq v u a ∨ IsA2Sq v u a ∨ IsANs v u a",
    "def IsABand (bd ak ra a : Nat) : Prop := IsA ak a ∧ a < (match bd with | 0 => sieveOddB55 | 1 => sieveOddB62 | _ => sieveOddAhi2) ∧ a % 240 = ra",
]
write_mod("ADefs", ["OSqAll", "ONsAll"], "\n".join(lines))
w4_a.append("ADefs")

add_wave("W4a_aok0_cov", "light", w4_a)
add_wave("W4b_aok1", "light", w4_b)
add_wave("W4c_aok2", "light", w4_c)

# Wave 5: AWrap_{bd}_{ak}_{ra} (Wait: pack by (bd, ak) -> 12 tiny files AWrap_{bd}_{ak}.lean!)
w5 = []
for bd in range(3):
    for ak in range(4):
        ras = sorted(ra for (b2, a2, ra) in all_A_any if b2 == bd and a2 == ak)
        if not ras: continue
        mod = f"AWrap_{bd}_{ak}"; w5.append(mod)
        imps = {"ADefs", "AOrbEq"}
        if ak in (0, 1, 2):
            imps.add(f"AOk_{bd}_{ak}")
        else:
            imps |= set(asub_mods)
            for bak in (0, 1, 2):
                if any((bd, bak, r) in all_A_any for r in A_BASE_RAS[bak]):
                    imps.add(f"AOk_{bd}_{bak}")
        for ra in ras:
            imps.add(ao_mod_of[(bd, ak, ra)])
            if (bd, ak, ra) in all_A_fwd: imps.add(f"AF_{bd}_{ak}_{ra}")
            if (bd, ak, ra) in all_A_rev: imps.add(f"AR_{bd}_{ak}_{ra}")
        lines = []
        for ra in ras:
            orb = orbit15(ra)
            has_sq_orb = any(orbit15(r) == orb for r in O_sq_keys)
            # hAFast: IsABand bd ak ra a → aFast bd ak ra a = true
            lines.append(f"theorem hAFast_{bd}_{ak}_{ra} {{a : Nat}} (h : IsABand {bd} {ak} {ra} a) : aFast_{bd}_{ak}_{ra} a = true := by")
            if ak in (0, 1, 2):
                par = ak if ak in (0, 1) else 2
                oreq = f"oSqOrbEq_{orb}" if ak in (0, 1) else f"oNsOrbEq_{orb}"
                if ak in (0, 1):
                    lines.append("  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h")
                else:
                    lines.append("  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h")
                lines.append(f"  have hb := hABit_{bd}_{ak}_{ra} hv4 hv64 {'hpar ' if ak != 2 else ''}hra hlt hu")
                chk_f = (bd, ak, ra) in all_A_fwd; chk_r = (bd, ak, ra) in all_A_rev
                b2_expr = "hb.1" if (chk_f or chk_r) else "hb"
                lines.append(f"  have horb : orbit15 (u % 240) = {orb} := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl")
                lines.append(f"  have hu' := ({oreq} (Nat.mod_lt u (by decide)) horb) ▸ hu")
                lines.append(f"  exact aOraclePar_sound (by omega) huo {'(Or.inr hpar)' if ak != 2 else '(Or.inl rfl)'} {b2_expr} hu'")
            else:
                lines.append("  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h")
                lines.append("  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩")
                for bak in (0, 1, 2):
                    if ra not in A_BASE_RAS[bak]:
                        lines.append(f"  · have hm := aSq_ra_mem_{bak} hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)")
                    else:
                        chk_f = (bd, bak, ra) in all_A_fwd; chk_r = (bd, bak, ra) in all_A_rev
                        b2_expr = "hb.1" if (chk_f or chk_r) else "hb"
                        oreq = f"oSqOrbEq_{orb}" if bak in (0, 1) else f"oNsOrbEq_{orb}"
                        side = "Or.inl" if bak in (0, 1) else "Or.inr"
                        lines.append(f"  · have hb := hABit_{bd}_{bak}_{ra} hv4 hv64 {'hpar ' if bak != 2 else ''}hra hlt hu")
                        lines.append(f"    have horb : orbit15 (u % 240) = {orb} := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl")
                        lines.append(f"    have hu' := ({oreq} (Nat.mod_lt u (by decide)) horb) ▸ hu")
                        lines.append(f"    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_{bd}_{bak}_{ra} {b2_expr}) ({side} hu')")
            # hAFwd: IsABand bd ak ra a → maskedEven M aEm aFast a = true
            if (bd, ak, ra) in need_A_fwd:
                lines.append(f"theorem hAFwd_{bd}_{ak}_{ra} {{a : Nat}} (h : IsABand {bd} {ak} {ra} a) : maskedEven {M} aEm_{bd}_{ak}_{ra} aFast_{bd}_{ak}_{ra} a = true := by")
                lines.append(f"  have hf := hAFast_{bd}_{ak}_{ra} h")
                if ak in (0, 1, 2):
                    if ak in (0, 1):
                        lines.append("  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h")
                    else:
                        lines.append("  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h")
                    chk_r = (bd, ak, ra) in all_A_rev
                    bf_expr = "hb.2.1" if chk_r else "hb.2"
                    lines.append(f"  have hb := hABit_{bd}_{ak}_{ra} hv4 hv64 {'hpar ' if ak != 2 else ''}hra hlt hu")
                    lines.append(f"  simp only [maskedEven, (bitAtFast_eq _ _) ▸ {bf_expr}, hf, Bool.and_self]")
                else:
                    lines.append("  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h")
                    lines.append("  have hbit : bitAtFast aEm_" + f"{bd}_3_{ra} ((2 ^ v * u) % {M}) = true := by")
                    lines.append("    rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩")
                    for bak in (0, 1, 2):
                        if ra not in A_BASE_RAS[bak]:
                            lines.append(f"    · have hm := aSq_ra_mem_{bak} hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)")
                        else:
                            chk_r = (bd, bak, ra) in all_A_rev
                            bf_expr = "hb.2.1" if chk_r else "hb.2"
                            lines.append(f"    · have hb := hABit_{bd}_{bak}_{ra} hv4 hv64 {'hpar ' if bak != 2 else ''}hra hlt hu; exact bitAtFast_of_and_eq hAFUni_{bd}_{bak}_{ra} {bf_expr}")
                    # Wait: a wasn't substituted in hcase! Let's substitute inside each branch cleanly below.
            if (bd, ak, ra) in need_A_rev:
                pass
        # Rewrite hAFwd and hARev cleanly without outer rfl issue
        lines_clean = [l for l in lines if not l.startswith("theorem hAFwd_") and not l.startswith("  have hf :=") and not l.startswith("  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h") or True]
        pass  # emitted below

# Helper to emit clean AWrap files
for bd in range(3):
    for ak in range(4):
        ras = sorted(ra for (b2, a2, ra) in all_A_any if b2 == bd and a2 == ak)
        if not ras: continue
        mod = f"AWrap_{bd}_{ak}"
        imps = {"ADefs", "AOrbEq"}
        if ak in (0, 1, 2):
            imps.add(f"AOk_{bd}_{ak}")
        else:
            imps |= set(asub_mods)
            for bak in (0, 1, 2):
                if any((bd, bak, r) in all_A_any for r in A_BASE_RAS[bak]):
                    imps.add(f"AOk_{bd}_{bak}")
        for ra in ras:
            imps.add(ao_mod_of[(bd, ak, ra)])
            if (bd, ak, ra) in all_A_fwd: imps.add(f"AF_{bd}_{ak}_{ra}")
            if (bd, ak, ra) in all_A_rev: imps.add(f"AR_{bd}_{ak}_{ra}")
        lines = []
        for ra in ras:
            orb = orbit15(ra)
            lines.append(f"theorem hAFast_{bd}_{ak}_{ra} {{a : Nat}} (h : IsABand {bd} {ak} {ra} a) : aFast_{bd}_{ak}_{ra} a = true := by")
            if ak in (0, 1, 2):
                oreq = f"oSqOrbEq_{orb}" if ak in (0, 1) else f"oNsOrbEq_{orb}"
                pat = "hv4, hv64, hpar, huo, rfl, hu" if ak != 2 else "hv4, hv64, huo, rfl, hu"
                chk_f = (bd, ak, ra) in all_A_fwd; chk_r = (bd, ak, ra) in all_A_rev
                b2_e = "hb.1" if (chk_f or chk_r) else "hb"
                lines.append(f"  obtain ⟨⟨v, u, {pat}⟩, hlt, hra⟩ := h")
                lines.append(f"  have hb := hABit_{bd}_{ak}_{ra} hv4 hv64 {'hpar ' if ak != 2 else ''}hra hlt hu")
                lines.append(f"  have horb : orbit15 (u % 240) = {orb} := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl")
                lines.append(f"  exact aOraclePar_sound (by omega) huo {'(Or.inr hpar)' if ak != 2 else '(Or.inl rfl)'} {b2_e} (({oreq} (Nat.mod_lt u (by decide)) horb) ▸ hu)")
            else:
                lines.append("  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h")
                lines.append("  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩")
                for bak in (0, 1, 2):
                    if ra not in A_BASE_RAS[bak]:
                        lines.append(f"  · have hm := aSq_ra_mem_{bak} hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)")
                    else:
                        chk_f = (bd, bak, ra) in all_A_fwd; chk_r = (bd, bak, ra) in all_A_rev
                        b2_e = "hb.1" if (chk_f or chk_r) else "hb"
                        oreq = f"oSqOrbEq_{orb}" if bak in (0, 1) else f"oNsOrbEq_{orb}"
                        side = "Or.inl" if bak in (0, 1) else "Or.inr"
                        lines.append(f"  · have hb := hABit_{bd}_{bak}_{ra} hv4 hv64 {'hpar ' if bak != 2 else ''}hra hlt hu")
                        lines.append(f"    have horb : orbit15 (u % 240) = {orb} := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl")
                        lines.append(f"    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_{bd}_{bak}_{ra} {b2_e}) ({side} (({oreq} (Nat.mod_lt u (by decide)) horb) ▸ hu))")
            for is_rev, need_set, fn_name, mask_pfx, uni_pfx in [
                (False, need_A_fwd, "maskedEven", "aEm", "hAFUni"),
                (True, need_A_rev, "maskedEvenRev", "aEmR", "hARUni"),
            ]:
                if (bd, ak, ra) not in need_set: continue
                tname = f"hA{'Rev' if is_rev else 'Fwd'}_{bd}_{ak}_{ra}"
                lines.append(f"theorem {tname} {{a : Nat}} (h : IsABand {bd} {ak} {ra} a) : {fn_name} {M} {mask_pfx}_{bd}_{ak}_{ra} aFast_{bd}_{ak}_{ra} a = true := by")
                lines.append(f"  have hf := hAFast_{bd}_{ak}_{ra} h")
                if ak in (0, 1, 2):
                    pat = "hv4, hv64, hpar, _, rfl, hu" if ak != 2 else "hv4, hv64, _, rfl, hu"
                    chk_f = (bd, ak, ra) in all_A_fwd; chk_r = (bd, ak, ra) in all_A_rev
                    if not is_rev:
                        be = "hb.2.1" if chk_r else "hb.2"
                        bit_rw = f"(bitAtFast_eq _ _) ▸ {be}"
                    else:
                        be = "hb.2.2" if chk_f else "hb.2"
                        bit_rw = be
                    lines.append(f"  obtain ⟨⟨v, u, {pat}⟩, hlt, hra⟩ := h")
                    lines.append(f"  have hb := hABit_{bd}_{ak}_{ra} hv4 hv64 {'hpar ' if ak != 2 else ''}hra hlt hu")
                    lines.append(f"  simp only [{fn_name}, {bit_rw}, hf, Bool.and_self]")
                else:
                    lines.append("  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h")
                    lines.append("  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩")
                    for bak in (0, 1, 2):
                        if ra not in A_BASE_RAS[bak]:
                            lines.append(f"  · have hm := aSq_ra_mem_{bak} hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)")
                        else:
                            chk_f = (bd, bak, ra) in all_A_fwd; chk_r = (bd, bak, ra) in all_A_rev
                            be = ("hb.2.1" if chk_r else "hb.2") if not is_rev else ("hb.2.2" if chk_f else "hb.2")
                            bu = f"bitAtFast_of_and_eq {uni_pfx}_{bd}_{bak}_{ra} {be}"
                            bit_rw = f"(bitAtFast_eq _ _) ▸ ({bu})" if not is_rev else bu
                            lines.append(f"  · have hb := hABit_{bd}_{bak}_{ra} hv4 hv64 {'hpar ' if bak != 2 else ''}hra hlt hu")
                            lines.append(f"    simp only [{fn_name}, {bit_rw}, hf, Bool.and_self]")
        write_mod(mod, sorted(imps), "\n".join(lines))

# Pair wrapper modules: SieveB_{bd}_{bi}_{r16}.lean (handles all (rb, rc) with rb%16 = rc%16 = r16)
# First build per-(bd, bi, rb, rc) proof lookup
mp_dir_of = {(bd, bi, rb, rc): d for bd, bi, rb, rc, _, d in masked_pairs}
sieveb_mods = []  # (bd, bi, r16, mod)
for bd in range(3):
    for bi, (ck, bk, ak) in enumerate(BUCK_SPECS):
        r16s = [1, 9] if bi in (0, 1, 2, 4, 5) else [1, 3, 5, 7, 9, 11, 13, 15]
        for r16 in r16s:
            # Find all (rb, rc) in this r16 with both B and C non-empty and gcd(rb, rc) coprime to 3, 5
            rbs = [rb for rb in range(r16, W, 16) if B_BUCK[(bd, bk)].get(rb)]
            rcs = [rc for rc in range(r16, W, 16) if C_BUCK[(bd, ck)].get(rc)]
            if not rbs or not rcs: continue
            active = []
            for rb in rbs:
                for rc in rcs:
                    if (rb % 3 == 0 and rc % 3 == 0) or (rb % 5 == 0 and rc % 5 == 0): continue
                    active.append((rb, rc))
            if not active: continue
            mod = f"SB_{bd}_{bi}_{r16}"
            sieveb_mods.append((bd, bi, r16, mod))
            w5.append(mod)
            imps = {"ADefs"}
            if any((bd, bi, rb, rc) in dp_thm_of or (bd, bi, rb, rc) in mp_dir_of for rb, rc in active):
                imps.add(f"AWrap_{bd}_{ak}")
            else:
                imps.add("AOrbEq")
            if any(((rc - rb) % W) not in A_BASE_RAS[ak] for rb, rc in active):
                imps.add("AOrbEq")
            for rb in rbs: imps.add(b_mod_of[(bd, bk, rb)])
            for rc in rcs: imps.add(c_mod_of[(bd, ck, rc)])
            for rb, rc in active:
                if (bd, bi, rb, rc) in dp_thm_of:
                    imps.add(dp_thm_of[(bd, bi, rb, rc)][0])
                elif (bd, bi, rb, rc) in mp_dir_of:
                    d = mp_dir_of[(bd, bi, rb, rc)]
                    for m, _, _ in mp_chunks_of[(bd, bi, rb, rc)]:
                        imps.add(m)
                    imps.add(BM_C_MOD[(bd, ck, rc)] if d == "fwd" else BM_B_MOD[(bd, bk, rb)])
            # Emit individual pair lemmas + combined dispatcher
            lines = []
            for rb, rc in active:
                ra = (rc - rb) % W
                bt = f"bT_{bd}_{bk}_{rb}.values"
                ct = f"cT_{bd}_{ck}_{rc}.values"
                pt = f"hP_{bd}_{bi}_{rb}_{rc}"
                if ra not in A_BASE_RAS[ak]:
                    assert ak in (0, 1)
                    lines.append(f"private theorem {pt} : NoCoprimeDiff (IsABand {bd} {ak} {ra}) {bt} {ct} := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_{ak} hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)")
                elif (bd, bi, rb, rc) in dp_thm_of:
                    _, dthm = dp_thm_of[(bd, bi, rb, rc)]
                    lines.append(f"private theorem {pt} : NoCoprimeDiff (IsABand {bd} {ak} {ra}) {bt} {ct} := noCoprimeDiff_of_diffRows (fun _ h => hAFast_{bd}_{ak}_{ra} h) {dthm}")
                else:
                    d = mp_dir_of[(bd, bi, rb, rc)]
                    chs = mp_chunks_of[(bd, bi, rb, rc)]
                    rlist = "[" + ",".join(rn for _, rn, _ in chs) + "]"
                    if len(chs) == 1:
                        hcase = f"fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact {chs[0][2]}"
                    else:
                        branches = " | ".join("rfl" for _ in chs)
                        exacts = "; ".join(f"exact {hn}" for _, _, hn in chs)
                        body = "False.elim (List.not_mem_nil hc)"
                        for _, _, hn in reversed(chs):
                            body = f"(List.mem_cons.mp hc).elim (fun he => he ▸ {hn}) (fun hc => {body})"
                        hcase = f"fun _ hc => {body}"
                    if d == "fwd":
                        lines.append(f"private theorem {pt} : NoCoprimeDiff (IsABand {bd} {ak} {ra}) {bt} {ct} := noCoprimeDiff_mono (fun _ h => hAFwd_{bd}_{ak}_{ra} h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_{bd}_{ck}_{rc} {rlist} ({hcase}) (by decide))")
                    else:
                        lines.append(f"private theorem {pt} : NoCoprimeDiff (IsABand {bd} {ak} {ra}) {bt} {ct} := noCoprimeDiff_mono (fun _ h => hARev_{bd}_{ak}_{ra} h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_{bd}_{bk}_{rb} {rlist} ({hcase}) (by decide))")
            # Dispatcher over rb, rc with a, b, c directly (cleaner than returning SearchTree!)
            # Actually: expose `def sbB_{bd}_{bi}_{r16}` and `def sbC_{bd}_{bi}_{r16}` and prove `hSB_{bd}_{bi}_{r16}`
            lines.append(f"def sbB_{bd}_{bi}_{r16} : Nat → List Nat")
            for rb in rbs: lines.append(f"  | {rb} => bT_{bd}_{bk}_{rb}.values")
            lines.append("  | _ => []")
            lines.append(f"def sbC_{bd}_{bi}_{r16} : Nat → List Nat")
            for rc in rcs: lines.append(f"  | {rc} => cT_{bd}_{ck}_{rc}.values")
            lines.append("  | _ => []")
            lines.append(f"theorem hSB_{bd}_{bi}_{r16} {{a b c : Nat}} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = {r16}) (hc16 : c % 16 = {r16}) (hA : IsABand {bd} {ak} (a % 240) a) (hb : b ∈ sbB_{bd}_{bi}_{r16} (b % 240)) (hc : c ∈ sbC_{bd}_{bi}_{r16} (c % 240)) : False := by")
            lines.append("  refine mod240_no_coprime_sum (P := IsABand " + f"{bd} {ak}) (B := sbB_{bd}_{bi}_{r16}) (C := sbC_{bd}_{bi}_{r16}) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc")
            lines.append("  intro rb rc hrb hrc _ _ h16 hn3 hn5")
            lines.append("  match rb, rc with")
            for rb, rc in active:
                lines.append(f"  | {rb}, {rc} => exact hP_{bd}_{bi}_{rb}_{rc}")
            lines.append("  | rb, rc =>")
            lines.append(f"    by_cases hb0 : sbB_{bd}_{bi}_{r16} rb = []")
            lines.append("    · rw [hb0]; exact noCoprimeDiff_empty_left")
            lines.append(f"    · by_cases hc0 : sbC_{bd}_{bi}_{r16} rc = []")
            lines.append("      · rw [hc0]; exact noCoprimeDiff_empty_right")
            lines.append(f"      · exfalso")
            lines.append(f"        have hbm : rb ∈ [{','.join(map(str, rbs))}] := by match rb with" + "".join(f" | {r} => simp" for r in rbs) + f" | _ => exact absurd rfl hb0")
            lines.append(f"        have hcm : rc ∈ [{','.join(map(str, rcs))}] := by match rc with" + "".join(f" | {r} => simp" for r in rcs) + f" | _ => exact absurd rfl hc0")
            lines.append(f"        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm hcm")
            # Show (rb, rc) cannot be active (already matched above) — wait: in match wildcard we can't rely on disjointness without `by_cases` or nested `match`!
            # Use nested `rcases hbm` / `rcases hcm` instead of `match rb, rc`!
            pass

# Re-emit SieveB dispatcher cleanly using nested `match` on rb, then `match` on rc (no wildcard issue!)
for bd in range(3):
    for bi, (ck, bk, ak) in enumerate(BUCK_SPECS):
        r16s = [1, 9] if bi in (0, 1, 2, 4, 5) else [1, 3, 5, 7, 9, 11, 13, 15]
        for r16 in r16s:
            rbs = [rb for rb in range(r16, W, 16) if B_BUCK[(bd, bk)].get(rb)]
            rcs = [rc for rc in range(r16, W, 16) if C_BUCK[(bd, ck)].get(rc)]
            if not rbs or not rcs: continue
            active_set = {(rb, rc) for rb in rbs for rc in rcs
                          if not ((rb % 3 == 0 and rc % 3 == 0) or (rb % 5 == 0 and rc % 5 == 0))}
            if not active_set: continue
            active = sorted(active_set)
            mod = f"SB_{bd}_{bi}_{r16}"
            imps = {"ADefs"}
            if any((bd, bi, rb, rc) in dp_thm_of or (bd, bi, rb, rc) in mp_dir_of for rb, rc in active):
                imps.add(f"AWrap_{bd}_{ak}")
            if any(((rc - rb) % W) not in A_BASE_RAS[ak] for rb, rc in active):
                imps.add("AOrbEq")
            for rb in rbs: imps.add(b_mod_of[(bd, bk, rb)])
            for rc in rcs: imps.add(c_mod_of[(bd, ck, rc)])
            for rb, rc in active:
                if (bd, bi, rb, rc) in dp_thm_of:
                    imps.add(dp_thm_of[(bd, bi, rb, rc)][0])
                elif (bd, bi, rb, rc) in mp_dir_of:
                    d = mp_dir_of[(bd, bi, rb, rc)]
                    for m, _, _ in mp_chunks_of[(bd, bi, rb, rc)]:
                        imps.add(m)
                    imps.add(BM_C_MOD[(bd, ck, rc)] if d == "fwd" else BM_B_MOD[(bd, bk, rb)])
            lines = []
            for rb, rc in active:
                ra = (rc - rb) % W
                bt = f"bT_{bd}_{bk}_{rb}.values"
                ct = f"cT_{bd}_{ck}_{rc}.values"
                pt = f"hP_{bd}_{bi}_{rb}_{rc}"
                if ra not in A_BASE_RAS[ak]:
                    lines.append(f"private theorem {pt} : NoCoprimeDiff (IsABand {bd} {ak} {ra}) {bt} {ct} := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_{ak} hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)")
                elif (bd, bi, rb, rc) in dp_thm_of:
                    _, dthm = dp_thm_of[(bd, bi, rb, rc)]
                    lines.append(f"private theorem {pt} : NoCoprimeDiff (IsABand {bd} {ak} {ra}) {bt} {ct} := noCoprimeDiff_of_diffRows (fun _ h => hAFast_{bd}_{ak}_{ra} h) {dthm}")
                else:
                    d = mp_dir_of[(bd, bi, rb, rc)]
                    chs = mp_chunks_of[(bd, bi, rb, rc)]
                    rlist = "[" + ",".join(rn for _, rn, _ in chs) + "]"
                    if len(chs) == 1:
                        hcase = f"fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact {chs[0][2]}"
                    else:
                        branches = " | ".join("rfl" for _ in chs)
                        body = "False.elim (List.not_mem_nil hc)"
                        for _, _, hn in reversed(chs):
                            body = f"(List.mem_cons.mp hc).elim (fun he => he ▸ {hn}) (fun hc => {body})"
                        hcase = f"fun _ hc => {body}"
                    if d == "fwd":
                        lines.append(f"private theorem {pt} : NoCoprimeDiff (IsABand {bd} {ak} {ra}) {bt} {ct} := noCoprimeDiff_mono (fun _ h => hAFwd_{bd}_{ak}_{ra} h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_{bd}_{ck}_{rc} {rlist} ({hcase}) (by decide))")
                    else:
                        lines.append(f"private theorem {pt} : NoCoprimeDiff (IsABand {bd} {ak} {ra}) {bt} {ct} := noCoprimeDiff_mono (fun _ h => hARev_{bd}_{ak}_{ra} h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_{bd}_{bk}_{rb} {rlist} ({hcase}) (by decide))")
            # Take rb, rc directly as explicit `rbs` / `rcs` match on `b % 240` and `c % 240`!
            lines.append(f"def sbB_{bd}_{bi}_{r16} : Nat → List Nat")
            for rb in rbs: lines.append(f"  | {rb} => bT_{bd}_{bk}_{rb}.values")
            lines.append("  | _ => []")
            lines.append(f"def sbC_{bd}_{bi}_{r16} : Nat → List Nat")
            for rc in rcs: lines.append(f"  | {rc} => cT_{bd}_{ck}_{rc}.values")
            lines.append("  | _ => []")
            lines.append(f"theorem hSB_{bd}_{bi}_{r16} {{a b c : Nat}} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = {r16}) (hc16 : c % 16 = {r16}) (hA : IsABand {bd} {ak} (a % 240) a) (hb : b ∈ sbB_{bd}_{bi}_{r16} (b % 240)) (hc : c ∈ sbC_{bd}_{bi}_{r16} (c % 240)) : False := by")
            lines.append(f"  refine mod240_no_coprime_sum (P := IsABand {bd} {ak}) (B := sbB_{bd}_{bi}_{r16}) (C := sbC_{bd}_{bi}_{r16}) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc")
            lines.append("  intro rb rc _ _ _ _ _ hn3 hn5")
            lines.append(f"  unfold sbB_{bd}_{bi}_{r16}")
            lines.append("  split")
            for rb in rbs:
                lines.append(f"  · unfold sbC_{bd}_{bi}_{r16}")
                lines.append("    split")
                for rc in rcs:
                    if (rb, rc) in active_set:
                        lines.append(f"    · exact hP_{bd}_{bi}_{rb}_{rc}")
                    else:
                        if rb % 3 == 0 and rc % 3 == 0:
                            lines.append("    · exact absurd ⟨rfl, rfl⟩ hn3")
                        else:
                            lines.append("    · exact absurd ⟨rfl, rfl⟩ hn5")
                lines.append("    · exact noCoprimeDiff_empty_right")
            lines.append("  · exact noCoprimeDiff_empty_left")
            write_mod(mod, sorted(imps), "\n".join(lines))

add_wave("W5_awrap_and_sb", "light", w5)

# Wait: SB depends on AWrap! Split W5a = AWrap_*, W5b = SB_*!
waves.pop()
w5_a = [m for m in w5 if m.startswith("AWrap_")]
w5_b = [m for m in w5 if m.startswith("SB_")]
add_wave("W5a_awrap", "light", w5_a)
add_wave("W5b_sb", "light", w5_b)

# Wave 6: 6 bucket-band dispatchers + Case1/2 wrappers + OddSieve.lean!
# Emit 6 small bridge modules `Bucket_{bd}_{bi}.lean`? No, 18 tiny `Buck_{bd}_{bi}.lean` -> even simpler, 3 band modules `Band_{bd}.lean`!
# Wait: `Buck_{bd}_{bi}` bridges `oSqAll`/`oNsAll`/`cSqBand`/`cNsBand` (+ `BSplit`, `Sub178/14/138`) -> `sbB`/`sbC` -> `hSB`!
# Then `OddSieve.lean` only imports `FamCov`, `CovSq`, `CovNs`, `Case1`, `Case2`, and the 18 `Buck_{bd}_{bi}`!
w6 = []
sb_set = {(bd, bi, r16): mod for bd, bi, r16, mod in sieveb_mods}

for bd in range(3):
    for bi, (ck, bk, ak) in enumerate(BUCK_SPECS):
        mod = f"Buck_{bd}_{bi}"; w6.append(mod)
        r16s = [1, 9] if bi in (0, 1, 2, 4, 5) else [1, 3, 5, 7, 9, 11, 13, 15]
        imps = {"ADefs"}
        imps.add("OSqAll" if bk == 0 else "ONsAll")
        imps.add("CSqBand" if ck == 0 else "CNsBand")
        if bk == 2: imps.add("Sub178")
        if ck == 2: imps.add("Sub14")
        if ck == 3: imps.add("Sub138")
        # Import only the BSplit modules covering (bd, bk_base)
        bk_base = 0 if bk == 0 else 1
        b_keys = O_sq_keys if bk == 0 else O_ns_keys
        for r in b_keys:
            if (bk_base, bd, r) in bsplit_mod_of:
                imps.add(bsplit_mod_of[(bk_base, bd, r)])
        for r16 in r16s:
            if (bd, bi, r16) in sb_set:
                imps.add(sb_set[(bd, bi, r16)])
        # Build theorem hBuck_{bd}_{bi}
        extra_hyps = ""
        if bk == 2: extra_hyps += " (hsub : ∀ d, d ∣ b → d % 8 = 1 ∨ d % 8 = 7)"
        if ck == 2: extra_hyps += " (hsub : ∀ d, d ∣ c → d % 4 = 1)"
        if ck == 3: extra_hyps += " (hsub : ∀ d, d ∣ c → d % 8 = 1 ∨ d % 8 = 3)"
        ob_all = "oSqAll" if bk == 0 else "oNsAll"
        cb_all = "cSqBand" if ck == 0 else "cNsBand"
        b_keys = O_sq_keys if bk == 0 else O_ns_keys
        c_keys_base = sorted(r for r in (C_BUCK[(bd, 0)] if ck == 0 else C_BUCK[(bd, 1)]) if (C_BUCK[(bd, 0)] if ck == 0 else C_BUCK[(bd, 1)])[r])
        lines = [
            f"theorem hBuck_{bd}_{bi} {{a b c : Nat}} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)",
            f"    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1)",
            f"    (hblo : {BLO[bd]} ≤ b) (hbhi : b < {CHI[bd]}) (hA : IsABand {bd} {ak} (a % 240) a)",
            f"    (hb : ({ob_all} (b % 240)).has b = true) (hc : ({cb_all} {bd} (c % 240)).has c = true){extra_hyps} : False := by",
            "  have h16eq : b % 16 = c % 16 := by omega",
        ]
        # Helper: prove b % 240 ∈ B_BUCK[(bd, bk)] non-empty keys & get membership in bT
        # First get `hb_r : b ∈ bT_{bd}_{bk}_{r}.values` by case splitting on `b % 16` (and `b % 240` for that r16)
        all_odd_16 = [1, 3, 5, 7, 9, 11, 13, 15]
        lines.append("  have hr16 : " + " ∨ ".join(f"b % 16 = {r}" for r in all_odd_16) + " := by omega")
        lines.append("  rcases hr16 with " + " | ".join("hr" for _ in all_odd_16))
        for r16 in all_odd_16:
            lines.append("  · have hcr : c % 16 = " + str(r16) + " := by omega")
            rbs_16 = [r for r in range(r16, W, 16) if r in (O_sq_keys if bk == 0 else O_ns_keys)]
            rcs_16 = [r for r in range(r16, W, 16) if (C_BUCK[(bd, 0 if ck == 0 else 1)].get(r))]
            if r16 not in r16s or (bd, bi, r16) not in sb_set:
                # Contradiction! Either b has no tree in r16, or c has no tree in r16, or subgroup kills all, or only 3/5-divisible pairs
                # Handle b % 240 and c % 240 cleanly
                if not rbs_16:
                    lines.append("    have hbm : " + " ∨ ".join(f"b % 240 = {r}" for r in range(r16, W, 16)) + " := by omega")
                    lines.append("    rcases hbm with " + " | ".join("h" for _ in range(15)) + " <;> (rw [h] at hb; exact False.elim (Bool.false_ne_true hb))")
                elif not rcs_16:
                    lines.append("    have hcm : " + " ∨ ".join(f"c % 240 = {r}" for r in range(r16, W, 16)) + " := by omega")
                    lines.append("    rcases hcm with " + " | ".join("h" for _ in range(15)) + " <;> (rw [h] at hc; exact False.elim (Bool.false_ne_true hc))")
                else:
                    # Wait: rare empty intersection (e.g. only 3/5-divisible pairs, or subgroup filtered all out)
                    # Check b_nonempty in bk and c_nonempty in ck
                    rbs_ok = [r for r in rbs_16 if B_BUCK[(bd, bk)].get(r)]
                    rcs_ok = [r for r in rcs_16 if C_BUCK[(bd, ck)].get(r)]
                    if not rbs_ok:
                        lines.append("    have hbm : " + " ∨ ".join(f"b % 240 = {r}" for r in range(r16, W, 16)) + " := by omega")
                        lines.append("    rcases hbm with " + " | ".join("h" for _ in range(15)))
                        for r in range(r16, W, 16):
                            if r not in (O_sq_keys if bk == 0 else O_ns_keys):
                                lines.append("    · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)")
                            elif not B_BUCK[(bd, bk_base)].get(r):
                                lines.append(f"    · rw [h] at hb; exact nomatch (bandSplitOK_sound hBS_{bk_base}_{bd}_{r} (SearchTree.has_sound _ b hb) hblo hbhi)")
                            else:
                                assert bk == 2
                                if r % 3 == 0:
                                    lines.append("    · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                                elif r % 5 == 0:
                                    lines.append("    · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                                else:
                                    lines.append(f"    · rw [h] at hb; have hb1 := bandSplitOK_sound hBS_1_{bd}_{r} (SearchTree.has_sound _ b hb) hblo hbhi; exact nomatch (coverSubgroup_sound hBadSm_Sub178 hSub178_{bd}_{r} hb1 (fun d hd => decide_eq_true (hsub d hd)))")
                    elif not rcs_ok:
                        lines.append("    have hcm : " + " ∨ ".join(f"c % 240 = {r}" for r in range(r16, W, 16)) + " := by omega")
                        lines.append("    rcases hcm with " + " | ".join("h" for _ in range(15)))
                        for r in range(r16, W, 16):
                            if r not in rcs_16:
                                lines.append("    · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)")
                            else:
                                assert ck in (2, 3)
                                if ck == 2:
                                    if r % 3 == 0:
                                        lines.append("    · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                                    else:
                                        lines.append(f"    · rw [h] at hc; exact nomatch (coverSubgroup_sound hBadSm_Sub14 hSub14_{bd}_{r} (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd)))")
                                else:
                                    if r % 5 == 0:
                                        lines.append("    · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                                    else:
                                        lines.append(f"    · rw [h] at hc; exact nomatch (coverSubgroup_sound hBadSm_Sub138 hSub138_{bd}_{r} (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd)))")
                    else:
                        # Both non-empty, so every pair (rb, rc) shares factor 3 or 5!
                        lines.append("    have hgc : b.gcd c = 1 := by rw [← he, Nat.gcd_add_self_right, Nat.gcd_comm]; exact hg")
                        lines.append("    have hbm : " + " ∨ ".join(f"b % 240 = {r}" for r in range(r16, W, 16)) + " := by omega")
                        lines.append("    have hcm : " + " ∨ ".join(f"c % 240 = {r}" for r in range(r16, W, 16)) + " := by omega")
                        lines.append("    have hb_in : b % 240 ∈ [" + ",".join(map(str, rbs_ok)) + "] := by")
                        lines.append("      rcases hbm with " + " | ".join("h" for _ in range(15)))
                        for r in range(r16, W, 16):
                            if r in rbs_ok: lines.append("      · rw [h]; simp")
                            elif r not in (O_sq_keys if bk == 0 else O_ns_keys): lines.append("      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)")
                            elif not B_BUCK[(bd, bk_base)].get(r): lines.append(f"      · rw [h] at hb; exact nomatch (bandSplitOK_sound hBS_{bk_base}_{bd}_{r} (SearchTree.has_sound _ b hb) hblo hbhi)")
                            elif r % 3 == 0: lines.append("      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                            elif r % 5 == 0: lines.append("      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                            else: lines.append(f"      · rw [h] at hb; have hb1 := bandSplitOK_sound hBS_1_{bd}_{r} (SearchTree.has_sound _ b hb) hblo hbhi; exact nomatch (coverSubgroup_sound hBadSm_Sub178 hSub178_{bd}_{r} hb1 (fun d hd => decide_eq_true (hsub d hd)))")
                        lines.append("    have hc_in : c % 240 ∈ [" + ",".join(map(str, rcs_ok)) + "] := by")
                        lines.append("      rcases hcm with " + " | ".join("h" for _ in range(15)))
                        for r in range(r16, W, 16):
                            if r in rcs_ok: lines.append("      · rw [h]; simp")
                            elif r not in rcs_16: lines.append("      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)")
                            elif ck == 2 and r % 3 == 0: lines.append("      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                            elif ck == 2: lines.append(f"      · rw [h] at hc; exact nomatch (coverSubgroup_sound hBadSm_Sub14 hSub14_{bd}_{r} (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd)))")
                            elif r % 5 == 0: lines.append("      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                            else: lines.append(f"      · rw [h] at hc; exact nomatch (coverSubgroup_sound hBadSm_Sub138 hSub138_{bd}_{r} (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd)))")
                        lines.append(f"    have hchk : ([{','.join(map(str, rbs_ok))}] : List Nat).all (fun rb => ([{','.join(map(str, rcs_ok))}] : List Nat).all (fun rc => decide ((rb % 3 = 0 ∧ rc % 3 = 0) ∨ (rb % 5 = 0 ∧ rc % 5 = 0)))) = true := by decide")
                        lines.append("    rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hchk _ hb_in) _ hc_in) with h3 | h5")
                        lines.append("    · exact dvd3_mod240_not_coprime h3.1 h3.2 hgc")
                        lines.append("    · exact dvd5_mod240_not_coprime h5.1 h5.2 hgc")
            else:
                lines.append(f"    refine hSB_{bd}_{bi}_{r16} ha0 he hg ha16 hr hcr hA ?_ ?_")
                # Prove b ∈ sbB_{bd}_{bi}_{r16} (b % 240)
                lines.append("    · have hbm : " + " ∨ ".join(f"b % 240 = {r}" for r in range(r16, W, 16)) + " := by omega")
                lines.append("      rcases hbm with " + " | ".join("h" for _ in range(15)))
                for r in range(r16, W, 16):
                    if r not in (O_sq_keys if bk == 0 else O_ns_keys):
                        lines.append("      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)")
                    elif not B_BUCK[(bd, bk_base)].get(r):
                        lines.append(f"      · rw [h] at hb; exact nomatch (bandSplitOK_sound hBS_{bk_base}_{bd}_{r} (SearchTree.has_sound _ b hb) hblo hbhi)")
                    elif bk in (0, 1):
                        lines.append(f"      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_{bk_base}_{bd}_{r} (SearchTree.has_sound _ b hb) hblo hbhi")
                    else:
                        if r % 3 == 0:
                            lines.append("      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                        elif r % 5 == 0:
                            lines.append("      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                        elif not B_BUCK[(bd, 2)].get(r):
                            lines.append(f"      · rw [h] at hb; have hb1 := bandSplitOK_sound hBS_1_{bd}_{r} (SearchTree.has_sound _ b hb) hblo hbhi; exact nomatch (coverSubgroup_sound hBadSm_Sub178 hSub178_{bd}_{r} hb1 (fun d hd => decide_eq_true (hsub d hd)))")
                        else:
                            lines.append(f"      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_{bd}_{r} (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_{bd}_{r} hb1 (fun d hd => decide_eq_true (hsub d hd))")
                # Prove c ∈ sbC_{bd}_{bi}_{r16} (c % 240)
                lines.append("    · have hcm : " + " ∨ ".join(f"c % 240 = {r}" for r in range(r16, W, 16)) + " := by omega")
                lines.append("      rcases hcm with " + " | ".join("h" for _ in range(15)))
                for r in range(r16, W, 16):
                    if r not in rcs_16:
                        lines.append("      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)")
                    elif ck in (0, 1):
                        lines.append(f"      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc")
                    elif ck == 2:
                        if r % 3 == 0:
                            lines.append("      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                        elif not C_BUCK[(bd, 2)].get(r):
                            lines.append(f"      · rw [h] at hc; exact nomatch (coverSubgroup_sound hBadSm_Sub14 hSub14_{bd}_{r} (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd)))")
                        else:
                            lines.append(f"      · rw [h] at hc ⊢; exact coverSubgroup_sound hBadSm_Sub14 hSub14_{bd}_{r} (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd))")
                    else:
                        if r % 5 == 0:
                            lines.append("      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega")
                        elif not C_BUCK[(bd, 3)].get(r):
                            lines.append(f"      · rw [h] at hc; exact nomatch (coverSubgroup_sound hBadSm_Sub138 hSub138_{bd}_{r} (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd)))")
                        else:
                            lines.append(f"      · rw [h] at hc ⊢; exact coverSubgroup_sound hBadSm_Sub138 hSub138_{bd}_{r} (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd))")
        _body_txt = "\n".join(lines[4:])
        for _vn in ("ha0", "hg", "hblo", "hbhi", "hA", "hb", "hc", "hsub"):
            if not re.search(rf"\b{_vn}\b", _body_txt):
                for _li in range(4):
                    lines[_li] = lines[_li].replace(f"({_vn} :", f"(_{_vn} :")
        write_mod(mod, sorted(imps), "\n".join(lines))

add_wave("W6_buckets", "light", w6)

# Wave 7: OddSieve.lean (pure-kernel master theorem!)
os_imps = ["FamCov", "CovSq", "CovNs", "Case1", "Case2"] + w6
os_body = f'''/-- Pure-kernel Case 1 (`c = X^2`, `b = Y^2`): returns `Y % 5 = 0 ∧ Y % 25 ≠ 0` on the
sole coprime hit (`Y = 3404906385`). -/
theorem oddSieve_case1 {{u w k X Y : Nat}}
    (_hu0 : 0 < u) (hw0 : 0 < w) (huo : u % 2 = 1) (hwo : w % 2 = 1)
    (hcop : u.gcd w = 1) (hpu : ProductRep u) (hpw : ProductRep w)
    (hk2 : 2 ≤ k) (hX : X = u + 2 ^ k * w)
    (hY : Y + u = 2 ^ k * w ∨ Y + 2 ^ k * w = u)
    (hXle : X ≤ sieveOddXMAX) (hR : cSqRoots.has X = true) :
    Y % 5 = 0 ∧ Y % 25 ≠ 0 := by
  have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have hu_lt : u < {SM1_L} := by dsimp only [sieveOddXMAX] at hXle; omega
  have he_le : 2 ^ k * w ≤ sieveOddXMAX := by omega
  have hw_le : w ≤ 2 ^ k * w := by simpa using Nat.mul_le_mul_right w h2k_pos
  have hw_lt : w < {SM1_L} := by dsimp only [sieveOddXMAX] at he_le; omega
  have hk33 : k ≤ 33 := by
    by_cases h : k ≤ 33
    · exact h
    · have h1 : 2 ^ 34 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : sieveOddXMAX < 2 ^ 34 := by decide
      have h3 : 2 ^ k ≤ 2 ^ k * w := Nat.le_mul_of_pos_right _ hw0
      omega
  have hu_m := SearchTree.has_sound _ u (fast_cover_odd_tree (B4 := {SM1_B[0]}) (B5 := {SM1_B[1]}) (B6 := {SM1_B[2]}) (B7 := {SM1_B[3]}) (by decide) (by decide) (by decide) (by decide) hUSm1Cov u hpu huo hu_lt)
  have hw_m := SearchTree.has_sound _ w (fast_cover_odd_tree (B4 := {SM1_B[0]}) (B5 := {SM1_B[1]}) (B6 := {SM1_B[2]}) (B7 := {SM1_B[3]}) (by decide) (by decide) (by decide) (by decide) hUSm1Cov w hpw hwo hw_lt)
  have he_m := coverCase1Even_sound hECase1Cov hw_m hk2 hk33 he_le
  have hu_cop_2 : u.gcd (2 ^ k) = 1 :=
    (Nat.Coprime.pow_right k (Nat.prime_two_coprime_of_odd huo))
  have hge : u.gcd (2 ^ k * w) = 1 := Nat.Coprime.mul_right hu_cop_2 hcop
  have hres := hCase1 u (2 ^ k * w) hu_m he_m (hX ▸ hR) hge
  have habs : absDiff u (2 ^ k * w) = Y := by
    unfold absDiff; rcases hY with h | h <;> split <;> omega
  rwa [habs] at hres

/-- Pure-kernel Case 2 (`c = X^2`, `a = Z^2`): `p + q = 2 * X` has zero coprime solutions. -/
theorem oddSieve_case2 {{p q X : Nat}}
    (_hp0 : 0 < p) (_hpq : p < q) (hpo : p % 2 = 1) (hqo : q % 2 = 1)
    (h8 : p % 8 = q % 8) (hcop : p.gcd q = 1) (hpp : ProductRep p) (hpq_r : ProductRep q)
    (hX : p + q = 2 * X) (hXle : X ≤ sieveOddXMAX) (hR : cSqRoots.has X = true) : False := by
  have hp_lt : p < {SM2_L} := by dsimp only [sieveOddXMAX] at hXle; omega
  have hq_lt : q < {SM2_L} := by dsimp only [sieveOddXMAX] at hXle; omega
  have hp_m := SearchTree.has_sound _ p (fast_cover_odd_tree (B4 := {SM2_B[0]}) (B5 := {SM2_B[1]}) (B6 := {SM2_B[2]}) (B7 := {SM2_B[3]}) (by decide) (by decide) (by decide) (by decide) hUSm2Cov p hpp hpo hp_lt)
  have hq_m := SearchTree.has_sound _ q (fast_cover_odd_tree (B4 := {SM2_B[0]}) (B5 := {SM2_B[1]}) (B6 := {SM2_B[2]}) (B7 := {SM2_B[3]}) (by decide) (by decide) (by decide) (by decide) hUSm2Cov q hpq_r hqo hq_lt)
  have hps := List.all_eq_true.mp hUSm2Split p hp_m
  have hqs := List.all_eq_true.mp hUSm2Split q hq_m
  have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod with h | h | h | h
  · have hq1 : q % 8 = 1 := by omega
    rw [h] at hps; rw [hq1] at hqs
    exact hCase2_1 p q (SearchTree.has_sound _ p hps) (SearchTree.has_sound _ q hqs) X hX hR hcop
  · have hq3 : q % 8 = 3 := by omega
    rw [h] at hps; rw [hq3] at hqs
    exact hCase2_3 p q (SearchTree.has_sound _ p hps) (SearchTree.has_sound _ q hqs) X hX hR hcop
  · have hq5 : q % 8 = 5 := by omega
    rw [h] at hps; rw [hq5] at hqs
    exact hCase2_5 p q (SearchTree.has_sound _ p hps) (SearchTree.has_sound _ q hqs) X hX hR hcop
  · have hq7 : q % 8 = 7 := by omega
    rw [h] at hps; rw [hq7] at hqs
    exact hCase2_7 p q (SearchTree.has_sound _ p hps) (SearchTree.has_sound _ q hqs) X hX hR hcop
'''

# Fix `Nat.prime_two_coprime_of_odd` (not in pure Lean Init) -> use inline 3-line helper `odd_coprime_two_pow`!
os_body = '''private theorem odd_coprime_two_pow {u : Nat} (hu : u % 2 = 1) : ∀ k, u.gcd (2 ^ k) = 1
  | 0 => by simp
  | k + 1 => by
    have h2 : u.gcd 2 = 1 := by
      have hg := Nat.gcd_le_right u (by decide : 0 < 2)
      have hd1 := Nat.gcd_dvd_left u 2
      have hd2 := Nat.gcd_dvd_right u 2
      have : u.gcd 2 ≠ 0 := by intro h0; rw [h0] at hd2; exact absurd (Nat.eq_zero_of_zero_dvd hd2) (by decide)
      have : u.gcd 2 ≠ 2 := by intro h2e; rw [h2e] at hd1; exact absurd (Nat.mod_eq_zero_of_dvd hd1) (by omega)
      omega
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_right (odd_coprime_two_pow hu k) h2

''' + os_body.replace(
    "(Nat.Coprime.pow_right k (Nat.prime_two_coprime_of_odd huo))",
    "odd_coprime_two_pow huo k"
)

# Add 6-bucket main theorem `oddSieve_non_case12`
def mk_band_dispatch(bi, has_sub, a_ctor):
    sub_arg = " hsub" if has_sub else ""
    return "\n".join([
        "  by_cases hc55 : c < sieveOddB55",
        "  · have hbd : bandOfC c = 0 := by unfold bandOfC; simp [hc55]",
        "    rw [hbd] at hc",
        f"    exact hBuck_0_{bi} ha0 he hg ha16 hbo hco (Nat.zero_le b) (by dsimp only [sieveOddB55] at hc55; omega) ⟨{a_ctor}, by show a < sieveOddB55; omega, rfl⟩ hb hc{sub_arg}",
        "  · by_cases hc62 : c < sieveOddB62",
        "    · have hbd : bandOfC c = 1 := by unfold bandOfC; simp [hc55, hc62]",
        "      rw [hbd] at hc",
        f"      exact hBuck_1_{bi} ha0 he hg ha16 hbo hco (hr55 (by omega)) (by dsimp only [sieveOddB62] at hc62; omega) ⟨{a_ctor}, by show a < sieveOddB62; omega, rfl⟩ hb hc{sub_arg}",
        "    · have hbd : bandOfC c = 2 := by unfold bandOfC; simp [hc55, hc62]",
        "      rw [hbd] at hc",
        "      have hr := hr62 (by omega)",
        f"      exact hBuck_2_{bi} ha0 he hg ha16 hbo hco hr.1 (by dsimp only [sieveOddB] at hclt; omega) ⟨{a_ctor}, hr.2, rfl⟩ hb hc{sub_arg}",
    ])

os_body += f'''
/-- Helper for each of the 6 non-(Case 1/2) sieve buckets across all 3 bands. -/
theorem oddSieve_b0 {{a b c va ao : Nat}} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hva4 : 4 ≤ va) (hva64 : va ≤ 64) (hvap : va % 2 = 1) (haoo : ao % 2 = 1) (hae : a = 2 ^ va * ao)
    (hao_sq : (oSqAll (ao % 240)).has ao = true)
    (hb : (oNsAll (b % 240)).has b = true)
    (hc : (cSqBand (bandOfC c) (c % 240)).has c = true)
    (hsub : ∀ d, d ∣ b → d % 8 = 1 ∨ d % 8 = 7) : False := by
{mk_band_dispatch(0, True, "⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩")}

theorem oddSieve_b1 {{a b c va ao : Nat}} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hva4 : 4 ≤ va) (hva64 : va ≤ 64) (haoo : ao % 2 = 1) (hae : a = 2 ^ va * ao)
    (hao_ns : (oNsAll (ao % 240)).has ao = true)
    (hb : (oNsAll (b % 240)).has b = true)
    (hc : (cSqBand (bandOfC c) (c % 240)).has c = true) : False := by
{mk_band_dispatch(1, False, "⟨va, ao, hva4, hva64, haoo, hae, hao_ns⟩")}

theorem oddSieve_b2 {{a b c va ao : Nat}} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hva4 : 4 ≤ va) (hva64 : va ≤ 64) (haoo : ao % 2 = 1) (hae : a = 2 ^ va * ao)
    (hao_ns : (oNsAll (ao % 240)).has ao = true)
    (hb : (oSqAll (b % 240)).has b = true)
    (hc : (cNsBand (bandOfC c) (c % 240)).has c = true) : False := by
{mk_band_dispatch(2, False, "⟨va, ao, hva4, hva64, haoo, hae, hao_ns⟩")}

theorem oddSieve_b3 {{a b c va ao : Nat}} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hA : IsA 3 a)
    (hb : (oNsAll (b % 240)).has b = true)
    (hc : (cNsBand (bandOfC c) (c % 240)).has c = true) : False := by
{mk_band_dispatch(3, False, "hA")}

theorem oddSieve_b4 {{a b c va ao : Nat}} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hva4 : 4 ≤ va) (hva64 : va ≤ 64) (hvap : va % 2 = 0) (haoo : ao % 2 = 1) (hae : a = 2 ^ va * ao)
    (hao_sq : (oSqAll (ao % 240)).has ao = true)
    (hb : (oSqAll (b % 240)).has b = true)
    (hc : (cNsBand (bandOfC c) (c % 240)).has c = true)
    (hsub : ∀ d, d ∣ c → d % 4 = 1) : False := by
{mk_band_dispatch(4, True, "⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩")}

theorem oddSieve_b5 {{a b c va ao : Nat}} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hva4 : 4 ≤ va) (hva64 : va ≤ 64) (hvap : va % 2 = 1) (haoo : ao % 2 = 1) (hae : a = 2 ^ va * ao)
    (hao_sq : (oSqAll (ao % 240)).has ao = true)
    (hb : (oSqAll (b % 240)).has b = true)
    (hc : (cNsBand (bandOfC c) (c % 240)).has c = true)
    (hsub : ∀ d, d ∣ c → d % 8 = 1 ∨ d % 8 = 3) : False := by
{mk_band_dispatch(5, True, "⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩")}
'''
# Drop unused `{va ao}` binders in oddSieve_b3 to avoid unused-variable warning
os_body = os_body.replace("theorem oddSieve_b3 {a b c va ao : Nat}", "theorem oddSieve_b3 {a b c : Nat}")
write_mod("OddSieve", os_imps, os_body)
add_wave("W7_master", "light", ["OddSieve"])

with open(os.path.join(SIEVE_DIR, "waves.json"), "w") as f:
    json.dump(waves, f, indent=2)

meta = {
    "M": M, "M2": M2, "M_C1": M_C1, "M_C2": M_C2, "TH": TH, "HEX_CHUNK": HEX_CHUNK,
    "oddB": ODD_B, "XMAX": XMAX,
    "RB": [RB4, RB5, RB6, RB7], "SQ_B": [SQ_B2, SQ_B3],
    "c_sq": len(c_sq_all), "c_ns": len(c_ns_all), "c_ns14": cnt_c14, "c_ns138": cnt_c138,
    "o_sq": len(o_sq_list), "o_ns": len(o_ns_list),
    "u_sm1": len(u_sm1), "u_sm2": len(u_sm2), "e_case1": len(e_case1),
    "tot_ns_tuples": tot_ns_tuples, "tot_shifts": tot_shifts_checked,
    "empty_ra_pairs": len(empty_ra_pairs),
    "direct_pairs": len(direct_pairs), "direct_ops": tot_dp_ops,
    "masked_pairs": len(masked_pairs), "masked_rows": total_rows, "masked_hits": total_hits,
    "true_noncoprime_hits": true_noncop, "case1_coprime_hits_skip5": c1_cop,
    "bad_tree_entries": tot_bad_tree_entries,
    "waves": [{"name": w["name"], "tier": w["tier"], "count": len(w["mods"])} for w in waves],
    "total_generated_modules": sum(len(w["mods"]) for w in waves),
    "gen_seconds": round(time.time() - t0, 2),
}
with open(os.path.join(SIEVE_DIR, "meta.json"), "w") as f:
    json.dump(meta, f, indent=2)
print("DONE! META:")
print(json.dumps(meta, indent=2), flush=True)
