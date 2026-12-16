#!/usr/bin/env python3
"""Generate pure-kernel Lean 4 Mixed445 sieve modules (4-full + 4-full = odd 5-full in [2^50, 2^51)).

Reuses Mask50 (4-full < 2^50, M = 800119, M2 = 65521, mod 48) and r24 Mask51 (5-full < 2^51).
Does NOT modify Mask50Core.lean or any Mask50*.lean file.
"""
import json, math, os, time

BASE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(BASE, "src")
os.makedirs(SRC, exist_ok=True)

for fn in os.listdir(SRC):
    if fn.startswith("Mixed445") and fn.endswith(".lean") and fn != "Mixed445Core.lean":
        os.remove(os.path.join(SRC, fn))

LO = 1 << 50  # 1125899906842624
HI = 1 << 51  # 2251799813685248
assert HI == 2 * LO

B4, B5, B6, B7 = 6888, 1176, 362, 156
assert (B4 + 1) ** 4 >= HI and B4 ** 4 < HI
assert (B5 + 1) ** 5 >= HI and B5 ** 5 < HI
assert (B6 + 1) ** 6 >= HI and B6 ** 6 < HI
assert (B7 + 1) ** 7 >= HI and B7 ** 7 < HI

M = 800119
M2 = 65521
EVOK_STEP = 2500

HDR = """set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
"""

t0 = time.time()

# 1. Primes up to B4 + 1
sieve = bytearray(b"\x01") * (B4 + 2)
sieve[0] = sieve[1] = 0
for i in range(2, int((B4 + 1) ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i : B4 + 2 : i] = b"\x00" * ((B4 + 1 - i * i) // i + 1)
primes = [i for i, v in enumerate(sieve) if v]

def enum_kfull(k, limit):
    out = []
    def gen(idx, cur):
        out.append(cur)
        for j in range(idx, len(primes)):
            p = primes[j]
            pk = p ** k
            if cur * pk >= limit:
                break
            v = cur * pk
            while v < limit:
                gen(j + 1, v)
                v *= p
    gen(0, 1)
    out.sort()
    return out

f4_all = enum_kfull(4, HI)
f4_lo = [x for x in f4_all if x < LO]
f4_hi = [x for x in f4_all if x >= LO]
assert len(f4_lo) == 41336

odd_keys = list(range(1, 48, 2))
lo_odds = [x for x in f4_lo if x & 1]
lo_evens = [x for x in f4_lo if not (x & 1)]
hi_odds = [x for x in f4_hi if x & 1]
hi_evens = [x for x in f4_hi if not (x & 1)]
assert len(lo_odds) == 10734 and len(lo_evens) == 30602

lo_evs = [[x for x in lo_evens if x % 3 == r3] for r3 in range(3)]
hi_evs = [[x for x in hi_evens if x % 3 == r3] for r3 in range(3)]
lo_b48 = {k: [x for x in lo_odds if x % 48 == k] for k in odd_keys}
hi_b48 = {k: [x for x in hi_odds if x % 48 == k] for k in odd_keys}

f5_all = enum_kfull(5, HI)
f5_hi_odd = [x for x in f5_all if x >= LO and (x & 1)]
c48 = {k: [x for x in f5_hi_odd if x % 48 == k] for k in odd_keys}
assert len(f5_hi_odd) == 393, f"Expected 393 odd 5-full in [2^50, 2^51), got {len(f5_hi_odd)}"

# Verify 0 true coprime hits in Python before emitting certificates
all_ev_set = set(lo_evens) | set(hi_evens)
all_odd_set = set(lo_odds) | set(hi_odds)
all_odd_sorted = sorted(all_odd_set)
true_hits = 0
for c in f5_hi_odd:
    for a in all_odd_sorted:
        if a >= c:
            break
        if (c - a) in all_ev_set and math.gcd(a, c) == 1:
            true_hits += 1
assert true_hits == 0, f"FOUND {true_hits} TRUE COPRIME HITS!"

def build_st(arr):
    if not arr:
        return "SearchTree.empty"
    mid = len(arr) // 2
    return f"SearchTree.node {arr[mid]} ({build_st(arr[:mid])}) ({build_st(arr[mid+1:])})"

def build_kt(pairs):
    if not pairs:
        return "KeyTree.empty"
    mid = len(pairs) // 2
    k, v = pairs[mid]
    return f"KeyTree.node {k} {v} ({build_kt(pairs[:mid])}) ({build_kt(pairs[mid+1:])})"

def emit_rcases_dispatch(f, var, keys, body_fn, indent="  "):
    if len(keys) == 1:
        f.write(f"{indent}have h1 : {var} = {keys[0]} := by omega\n")
        f.write(f"{indent}subst h1\n")
        body_fn(keys[0], indent)
    else:
        disj = " ∨ ".join(f"{var} = {k}" for k in keys)
        f.write(f"{indent}have h_{var} : {disj} := by omega\n")
        f.write(f"{indent}rcases h_{var} with " + " | ".join("rfl" for _ in keys) + "\n")
        for k in keys:
            body_fn(k, indent + "· ")

waves = [["Mixed445Core"]]

# Wave 1: C48 lists, d51 even/odd SearchTrees, m50 reversed even masks
w1 = []
w1.append("Mixed445C48")
with open(f"{SRC}/Mixed445C48.lean", "w") as f:
    f.write(f"import Mixed445Core\nnamespace JSP000780.Finite\n{HDR}\n")
    for k in odd_keys:
        f.write(f"def mx445C{k} : List Nat := [{','.join(map(str, c48[k]))}]\n")
    f.write("def mx445C : Nat → List Nat\n")
    for k in odd_keys:
        f.write(f"  | {k} => mx445C{k}\n")
    f.write("  | _ => []\n")
    f.write("end JSP000780.Finite\n")

for r3 in range(3):
    mod = f"Mixed445DETree{r3}"
    w1.append(mod)
    with open(f"{SRC}/{mod}.lean", "w") as f:
        f.write(f"import Mixed445Core\nnamespace JSP000780.Finite\n{HDR}\n")
        f.write(f"def d51E{r3} : SearchTree := {build_st(hi_evs[r3])}\n")
        f.write("end JSP000780.Finite\n")

w1.append("Mixed445DOTrees")
with open(f"{SRC}/Mixed445DOTrees.lean", "w") as f:
    f.write(f"import Mixed445Core\nnamespace JSP000780.Finite\n{HDR}\n")
    for k in odd_keys:
        f.write(f"def d51O{k} : SearchTree := {build_st(hi_b48[k])}\n")
    f.write("def d51O : Nat → SearchTree\n")
    for k in odd_keys:
        f.write(f"  | {k} => d51O{k}\n")
    f.write("  | _ => SearchTree.empty\n")
    f.write("end JSP000780.Finite\n")

lo_emrev = []
for r3 in range(3):
    emr = 0
    for y in lo_evs[r3]:
        emr |= 1 << ((M - (y % M)) % M)
    lo_emrev.append(emr)
    mod = f"Mixed445MEvRev{r3}"
    w1.append(mod)
    with open(f"{SRC}/{mod}.lean", "w") as f:
        f.write(f"import Mixed445Core\nimport Mask50Ev{r3}\nnamespace JSP000780.Finite\n{HDR}\n")
        f.write(f"def m50emRev{r3} : Nat := 0x{emr:x}\n")
        f.write(f"def m50evRev{r3} (n : Nat) : Bool := maskedEvenRev {M} m50emRev{r3} m50efast{r3} n\n")
        f.write("end JSP000780.Finite\n")
waves.append(w1)

# Wave 2: DTrees, d51 rev even masks, m50 rev mask OK chunks, COK (against r24 Mask51Data)
w2 = []
w2.append("Mixed445DTrees")
with open(f"{SRC}/Mixed445DTrees.lean", "w") as f:
    f.write("import Mixed445DETree0\nimport Mixed445DETree1\nimport Mixed445DETree2\nimport Mixed445DOTrees\n")
    f.write("namespace JSP000780.Finite\n")
    f.write("def d51E : Nat → SearchTree\n  | 0 => d51E0\n  | 1 => d51E1\n  | 2 => d51E2\n  | _ => SearchTree.empty\n")
    f.write("end JSP000780.Finite\n")

hi_emrev = []
for r3 in range(3):
    emr = 0
    em2 = 0
    for y in hi_evs[r3]:
        emr |= 1 << ((M - (y % M)) % M)
        em2 |= 1 << (y % M2)
    hi_emrev.append(emr)
    mod = f"Mixed445DEvRev{r3}"
    w2.append(mod)
    with open(f"{SRC}/{mod}.lean", "w") as f:
        f.write(f"import Mixed445DETree{r3}\nnamespace JSP000780.Finite\n{HDR}\n")
        f.write(f"def d51emRev{r3} : Nat := 0x{emr:x}\n")
        f.write(f"def d51em2_{r3} : Nat := 0x{em2:x}\n")
        f.write(f"def d51efast{r3} (n : Nat) : Bool := evenFast {M2} d51em2_{r3} d51E{r3} n\n")
        f.write(f"def d51evRev{r3} (n : Nat) : Bool := maskedEvenRev {M} d51emRev{r3} d51efast{r3} n\n")
        f.write("end JSP000780.Finite\n")

m_evrev_ok = {0: [], 1: [], 2: []}
for r3 in range(3):
    n_ev = len(lo_evs[r3])
    n_ch = (n_ev + EVOK_STEP - 1) // EVOK_STEP
    for i in range(n_ch):
        mod = f"Mixed445MEvRevOK{r3}_{i}"
        w2.append(mod)
        m_evrev_ok[r3].append(mod)
        with open(f"{SRC}/{mod}.lean", "w") as f:
            f.write(f"import Mixed445MEvRev{r3}\nnamespace JSP000780.Finite\n{HDR}\n")
            f.write(f"theorem m50evrevok{r3}_{i} : evenMaskRevOK {M} m50emRev{r3} ((m50E{r3}.values.drop {i * EVOK_STEP}).take {EVOK_STEP}) = true := by decide\n")
            f.write("end JSP000780.Finite\n")

# Verify r24 m51O1..31 elements >= 2^50 all land in mx445C
w2.append("Mixed445COK")
with open(f"{SRC}/Mixed445COK.lean", "w") as f:
    f.write(f"import Mixed445C48\nimport Mask51Data\nnamespace JSP000780.Finite\n{HDR}\n")
    r32_keys = list(range(1, 32, 2))
    for r32 in r32_keys:
        f.write(f"theorem mx445cok_{r32} : hiBucketsOK {LO} mx445C m51O{r32}.values = true := by decide\n")
    f.write(f"theorem mx445C_of_m51O (c : Nat) (hodd : c % 2 = 1) (hge : {LO} ≤ c)\n")
    f.write(f"    (hmem : c ∈ (m51O (c % 32)).values) : c ∈ mx445C (c % 48) := by\n")
    f.write("  generalize hr : c % 32 = r32 at hmem\n")
    def body_r32(r32, ind):
        f.write(f"{ind}exact hiBucketsOK_sound mx445cok_{r32} hmem hge\n")
    emit_rcases_dispatch(f, "r32", r32_keys, body_r32)
    f.write("end JSP000780.Finite\n")
waves.append(w2)

# Wave 3: d51 odd buckets (24), d51 rev2 mask OK chunks, d51 coverage chunks, MEvRevOK assembler
w3 = []
lo_bm = {}
for k in odd_keys:
    bm = 0
    seen = set()
    for x in lo_b48[k]:
        r = x % M
        assert r not in seen
        seen.add(r)
        bm |= 1 << r
    lo_bm[k] = bm

hi_bm = {}
for k in odd_keys:
    bm = 0
    ktp = []
    seen = set()
    for x in hi_b48[k]:
        r = x % M
        assert r not in seen, f"Collision in d51 bucket {k} at M={M}!"
        seen.add(r)
        bm |= 1 << r
        ktp.append((r, x))
    ktp.sort()
    hi_bm[k] = bm
    mod = f"Mixed445DB{k}"
    w3.append(mod)
    with open(f"{SRC}/{mod}.lean", "w") as f:
        f.write(f"import Mixed445DOTrees\nnamespace JSP000780.Finite\n{HDR}\n")
        f.write(f"def d51bm{k} : Nat := 0x{bm:x}\n")
        f.write(f"def d51K{k} : KeyTree := {build_kt(ktp)}\n")
        f.write(f"theorem d51bucket{k} : bucketOK {M} d51bm{k} d51K{k} d51O{k}.values = true :=\n")
        f.write("  bucketOKFast_sound (by decide)\n")
        f.write("end JSP000780.Finite\n")

d_evrev_ok = {0: [], 1: [], 2: []}
for r3 in range(3):
    n_ev = len(hi_evs[r3])
    n_ch = (n_ev + EVOK_STEP - 1) // EVOK_STEP
    for i in range(n_ch):
        mod = f"Mixed445DEvRevOK{r3}_{i}"
        w3.append(mod)
        d_evrev_ok[r3].append(mod)
        with open(f"{SRC}/{mod}.lean", "w") as f:
            f.write(f"import Mixed445DEvRev{r3}\nnamespace JSP000780.Finite\n{HDR}\n")
            f.write(f"theorem d51evrevok{r3}_{i} : evenMaskRev2OK {M} {M2} d51emRev{r3} d51em2_{r3} ((d51E{r3}.values.drop {i * EVOK_STEP}).take {EVOK_STEP}) = true := by decide\n")
            f.write("end JSP000780.Finite\n")

w3.append("Mixed445MEvRevOK")
with open(f"{SRC}/Mixed445MEvRevOK.lean", "w") as f:
    for r3 in range(3):
        for m in m_evrev_ok[r3]:
            f.write(f"import {m}\n")
    f.write(f"import Mask50EvOK\nnamespace JSP000780.Finite\n{HDR}\n")
    for r3 in range(3):
        n_ch = len(m_evrev_ok[r3])
        f.write(f"theorem m50evrevok{r3} : evenMaskRevOK {M} m50emRev{r3} m50E{r3}.values = true := by\n")
        f.write(f"  refine evenMaskRevOK_of_chunks {EVOK_STEP} (by decide) {n_ch} (by decide) fun i hi => ?_\n")
        for i in range(n_ch - 1):
            f.write(f"  by_cases h{i} : i = {i}\n  · subst h{i}; exact m50evrevok{r3}_{i}\n")
        f.write(f"  have hlast : i = {n_ch - 1} := by omega\n  subst hlast; exact m50evrevok{r3}_{n_ch - 1}\n\n")
    f.write("def m50EmRev : Nat → Nat → Bool\n  | 0 => m50evRev0\n  | 1 => m50evRev1\n  | 2 => m50evRev2\n  | _ => fun _ => false\n\n")
    f.write("theorem m50hEmRev : ∀ r3 n, r3 < 3 → (m50E r3).has n = true → m50EmRev r3 n = true := by\n")
    f.write("  intro r3 n hr h\n  match r3 with\n")
    for r3 in range(3):
        f.write(f"  | {r3} => exact even_mem_to_maskedRev_of_em m50evok{r3} m50evrevok{r3} h\n")
    f.write("  | _ + 3 => omega\n")
    f.write("end JSP000780.Finite\n")

# Coverage chunks for [2^50, 2^51) using covered48Hi
def count_fastXY(x, y):
    if x == 0 or y == 0:
        return 0
    p2 = (x ** 4) * (y ** 5)
    if p2 >= HI:
        return 0
    cnt = 0
    for z in range(1, B6 + 1):
        p3 = p2 * (z ** 6)
        if p3 >= HI:
            break
        for w in range(1, B7 + 1):
            if p3 * (w ** 7) >= HI:
                break
            cnt += 1
    return cnt

def count_fastAt(x):
    if x == 0:
        return 0
    p1 = x ** 4
    if p1 >= HI:
        return 0
    cnt = 0
    for y in range(1, B5 + 1):
        p2 = p1 * (y ** 5)
        if p2 >= HI:
            break
        for z in range(1, B6 + 1):
            p3 = p2 * (z ** 6)
            if p3 >= HI:
                break
            for w in range(1, B7 + 1):
                if p3 * (w ** 7) >= HI:
                    break
                cnt += 1
    return cnt

COV_TARGET = 4000
COV_MAX_SPAN = 256
T_SPLIT = 4
dcov_mods = []
small_ranges = {}
tot_tuples = 0
for x in range(T_SPLIT):
    ranges = []
    cur_start = 0
    cur_cnt = 0
    for y in range(B5 + 1):
        c = count_fastXY(x, y)
        tot_tuples += c
        if cur_cnt > 0 and (cur_cnt + c > COV_TARGET or y - cur_start >= COV_MAX_SPAN):
            ranges.append((cur_start, y - cur_start))
            cur_start = y
            cur_cnt = c
        else:
            cur_cnt += c
    ranges.append((cur_start, B5 + 1 - cur_start))
    small_ranges[x] = ranges
    for idx, (st, ln) in enumerate(ranges):
        mod = f"Mixed445DCovX{x}Y{idx}"
        dcov_mods.append(mod)
        w3.append(mod)
        with open(f"{SRC}/{mod}.lean", "w") as f:
            f.write(f"import Mixed445DTrees\nnamespace JSP000780.Finite\n{HDR}\n")
            f.write(f"theorem d51cX{x}Y{idx} : (List.range' {st} {ln}).all (fun y => (fastXY {HI} {B6} {B7} {x} y).all (covered48Hi {LO} d51E d51O)) = true := by decide\n")
            f.write("end JSP000780.Finite\n")

large_ranges = []
cur_start = T_SPLIT
cur_cnt = 0
for x in range(T_SPLIT, B4 + 1):
    c = count_fastAt(x)
    tot_tuples += c
    if cur_cnt > 0 and (cur_cnt + c > COV_TARGET or x - cur_start >= COV_MAX_SPAN):
        large_ranges.append((cur_start, x - cur_start))
        cur_start = x
        cur_cnt = c
    else:
        cur_cnt += c
large_ranges.append((cur_start, B4 + 1 - cur_start))
for idx, (st, ln) in enumerate(large_ranges):
    mod = f"Mixed445DCov{idx}"
    dcov_mods.append(mod)
    w3.append(mod)
    with open(f"{SRC}/{mod}.lean", "w") as f:
        f.write(f"import Mixed445DTrees\nnamespace JSP000780.Finite\n{HDR}\n")
        f.write(f"theorem d51c{idx} : (List.range' {st} {ln}).all (fun x => (fastAt {HI} {B5} {B6} {B7} x).all (covered48Hi {LO} d51E d51O)) = true := by decide\n")
        f.write("end JSP000780.Finite\n")
waves.append(w3)

# Wave 4: DEvRevOK, DCov, and 3 * 24 reverse-diff scan modules (A, B, C)
w4 = []
w4.append("Mixed445DEvRevOK")
with open(f"{SRC}/Mixed445DEvRevOK.lean", "w") as f:
    for r3 in range(3):
        for m in d_evrev_ok[r3]:
            f.write(f"import {m}\n")
    f.write(f"import Mixed445DTrees\nnamespace JSP000780.Finite\n{HDR}\n")
    for r3 in range(3):
        n_ch = len(d_evrev_ok[r3])
        f.write(f"theorem d51evrevok{r3} : evenMaskRev2OK {M} {M2} d51emRev{r3} d51em2_{r3} d51E{r3}.values = true := by\n")
        f.write(f"  refine evenMaskRev2OK_of_chunks {EVOK_STEP} (by decide) {n_ch} (by decide) fun i hi => ?_\n")
        for i in range(n_ch - 1):
            f.write(f"  by_cases h{i} : i = {i}\n  · subst h{i}; exact d51evrevok{r3}_{i}\n")
        f.write(f"  have hlast : i = {n_ch - 1} := by omega\n  subst hlast; exact d51evrevok{r3}_{n_ch - 1}\n\n")
    f.write("def d51EmRev : Nat → Nat → Bool\n  | 0 => d51evRev0\n  | 1 => d51evRev1\n  | 2 => d51evRev2\n  | _ => fun _ => false\n\n")
    f.write("theorem d51hEmRev : ∀ r3 n, r3 < 3 → (d51E r3).has n = true → d51EmRev r3 n = true := by\n")
    f.write("  intro r3 n hr h\n  match r3 with\n")
    for r3 in range(3):
        f.write(f"  | {r3} => exact even_mem_to_maskedRev2 d51evrevok{r3} h\n")
    f.write("  | _ + 3 => omega\n")
    f.write("end JSP000780.Finite\n")

w4.append("Mixed445DCov")
with open(f"{SRC}/Mixed445DCov.lean", "w") as f:
    for m in dcov_mods:
        f.write(f"import {m}\n")
    f.write(f"namespace JSP000780.Finite\n{HDR}\n")
    for x in range(T_SPLIT):
        rs = small_ranges[x]
        f.write(f"theorem d51covX{x} : ∀ y, y ≤ {B5} → (fastXY {HI} {B6} {B7} {x} y).all (covered48Hi {LO} d51E d51O) = true := by\n")
        f.write("  intro y hy\n")
        for idx, (st, ln) in enumerate(rs[:-1]):
            f.write(f"  by_cases h{idx} : y < {st + ln}\n  · exact List.all_eq_true.mp d51cX{x}Y{idx} y (List.mem_range'_1.mpr (by omega))\n")
        f.write(f"  exact List.all_eq_true.mp d51cX{x}Y{len(rs)-1} y (List.mem_range'_1.mpr (by omega))\n\n")
    f.write(f"theorem d51small : ∀ x, x < {T_SPLIT} → x ≤ {B4} → ∀ y, y ≤ {B5} → (fastXY {HI} {B6} {B7} x y).all (covered48Hi {LO} d51E d51O) = true := by\n")
    f.write("  intro x ht hx y hy\n")
    for x in range(T_SPLIT - 1):
        f.write(f"  by_cases h{x} : x = {x}\n  · subst h{x}; exact d51covX{x} y hy\n")
    f.write(f"  have hlast : x = {T_SPLIT - 1} := by omega\n  subst hlast; exact d51covX{T_SPLIT - 1} y hy\n\n")
    f.write(f"theorem d51large : ∀ x, {T_SPLIT} ≤ x → x ≤ {B4} → (fastAt {HI} {B5} {B6} {B7} x).all (covered48Hi {LO} d51E d51O) = true := by\n")
    f.write("  intro x ht hx\n")
    for idx, (st, ln) in enumerate(large_ranges[:-1]):
        f.write(f"  by_cases h{idx} : x < {st + ln}\n  · exact List.all_eq_true.mp d51c{idx} x (List.mem_range'_1.mpr (by omega))\n")
    f.write(f"  exact List.all_eq_true.mp d51c{len(large_ranges)-1} x (List.mem_range'_1.mpr (by omega))\n\n")
    f.write(f"theorem d51complete : ∀ n, ProductRep n → {LO} ≤ n → n < {HI} → covered48 d51E d51O n = true :=\n")
    f.write(f"  fast_cover48_hi_split (T := {T_SPLIT}) (B4 := {B4}) (by decide) (by decide) (by decide) (by decide) d51small d51large\n")
    f.write("end JSP000780.Finite\n")

maskM = (1 << M) - 1
def get_hits(em, bm, shift):
    rot = ((em >> shift) | ((em << (M - shift)) & maskM)) if shift else em
    inter = bm & rot
    js = []
    while inter:
        lsb = inter & -inter
        js.append(lsb.bit_length() - 1)
        inter ^= lsb
    return js

pairs_by_kx = {kx: [] for kx in odd_keys}
for kx in odd_keys:
    for kc in odd_keys:
        if kx % 16 == kc % 16 and not (kx % 3 == 0 and kc % 3 == 0):
            pairs_by_kx[kx].append((kc, (kc + 48 - kx) % 3))

tot_rows = {"A": 0, "B": 0, "C": 0}
tot_hits = {"A": 0, "B": 0, "C": 0}
scan_mods = []

case_cfg = [
    ("A", lo_bm, lo_emrev, "Mask50B", "m50bm", "m50K", "m50bucket", "m50O", "Mixed445MEvRev", "m50emRev", "m50efast", "m50evRev"),
    ("B", lo_bm, hi_emrev, "Mask50B", "m50bm", "m50K", "m50bucket", "m50O", "Mixed445DEvRev", "d51emRev", "d51efast", "d51evRev"),
    ("C", hi_bm, lo_emrev, "Mixed445DB", "d51bm", "d51K", "d51bucket", "d51O", "Mixed445MEvRev", "m50emRev", "m50efast", "m50evRev"),
]

for cname, bm_map, emrev_list, bmod_pfx, bm_pfx, k_pfx, bok_pfx, o_pfx, emod_pfx, em_pfx, efast_pfx, ev_pfx in case_cfg:
    for kx in odd_keys:
        kcs = pairs_by_kx[kx]
        mod = f"Mixed445Scan{cname}{kx}"
        w4.append(mod)
        scan_mods.append(mod)
        r3s_used = sorted({r3 for _, r3 in kcs})
        bm = bm_map[kx]
        with open(f"{SRC}/{mod}.lean", "w") as f:
            f.write(f"import Mixed445C48\nimport {bmod_pfx}{kx}\n")
            for r3 in r3s_used:
                f.write(f"import {emod_pfx}{r3}\n")
            f.write(f"namespace JSP000780.Finite\n{HDR}\n")
            for kc, r3 in kcs:
                emr = emrev_list[r3]
                items = []
                for c in c48[kc]:
                    shift = (M - (c % M)) % M
                    js = get_hits(emr, bm, shift)
                    tot_rows[cname] += 1
                    tot_hits[cname] += len(js)
                    items.append(f"({c}, [{','.join(map(str, js))}])")
                f.write(f"def mx445r{cname}_{kx}_{kc} : List (Nat × List Nat) := [{','.join(items)}]\n")
                f.write(f"theorem mx445{cname}_{kx}_{kc} : revDiffPairsOK {ev_pfx}{r3} {o_pfx}{kx}.values mx445C{kc} :=\n")
                f.write(f"  revDiffPairsOK_of_certs (by decide) {bok_pfx}{kx} mx445r{cname}_{kx}_{kc} (by decide) (by decide)\n")
            f.write("end JSP000780.Finite\n")
waves.append(w4)

# Wave 5: Final Mixed445.lean
with open(f"{SRC}/Mixed445.lean", "w") as f:
    f.write("import Mask50Cov\nimport Mask51\nimport Mixed445COK\nimport Mixed445MEvRevOK\nimport Mixed445DEvRevOK\nimport Mixed445DCov\n")
    for m in scan_mods:
        f.write(f"import {m}\n")
    f.write(f"namespace JSP000780.Finite\n{HDR}\n")

    for cname, em_fn, o_fn in [("A", "m50EmRev", "m50O"), ("B", "d51EmRev", "m50O"), ("C", "m50EmRev", "d51O")]:
        f.write(f"theorem mx445{cname}All : ∀ kx kc, kx < 48 → kc < 48 → kx % 2 = 1 → kc % 2 = 1 →\n")
        f.write(f"    kx % 16 = kc % 16 → ¬ (kx % 3 = 0 ∧ kc % 3 = 0) →\n")
        f.write(f"    revDiffPairsOK ({em_fn} ((kc + 48 - kx) % 3)) ({o_fn} kx).values (mx445C kc) := by\n")
        f.write("  intro kx kc hkx hkc hox hoc h16 hn3\n")
        def make_outer(cname=cname):
            def body_kx(kx, ind):
                kcs = [kc for kc, _ in pairs_by_kx[kx]]
                disj = " ∨ ".join(f"kc = {kc}" for kc in kcs)
                f.write(f"{ind}have hkcs : {disj} := by omega\n")
                pad = " " * (len(ind))
                f.write(f"{pad}rcases hkcs with " + " | ".join("rfl" for _ in kcs) + "\n")
                for kc in kcs:
                    f.write(f"{pad}· exact mx445{cname}_{kx}_{kc}\n")
            return body_kx
        emit_rcases_dispatch(f, "kx", odd_keys, make_outer())
        f.write("\n")

    f.write("private theorem productRep_pos_mx {n : Nat} (h : ProductRep n) : 0 < n := by\n")
    f.write("  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := h\n")
    f.write("  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos\n")
    f.write("    (Nat.pow_pos hx) (Nat.pow_pos hy)) (Nat.pow_pos hz)) (Nat.pow_pos hw)\n\n")

    f.write("theorem mask_mixed445_no_coprime_sum_hi (a b c : Nat)\n")
    f.write("    (ha : ProductRep a) (hb : ProductRep b) (hc : ProductRep5 c)\n")
    f.write(f"    (hlo : {LO} ≤ c) (hhi : c < {HI}) (hodd : c % 2 = 1)\n")
    f.write("    (hg : a.gcd b = 1) : a + b ≠ c := by\n")
    f.write("  have hc5 := m51complete c hc hhi\n")
    f.write("  rcases covered5_cases hc5 with ⟨h32, _⟩ | ⟨_, hcmem⟩\n")
    f.write("  · omega\n")
    f.write("  · exact mixed445_no_coprime_sum (LO := " + str(LO) + ") (HI := " + str(HI) + ") (by decide)\n")
    f.write("      m50E m50O d51E d51O m50EmRev d51EmRev mx445C\n")
    f.write("      m50hEmRev d51hEmRev m50complete d51complete\n")
    f.write("      mx445AAll mx445BAll mx445CAll\n")
    f.write("      ha hb (productRep_pos_mx ha) (productRep_pos_mx hb)\n")
    f.write("      (mx445C_of_m51O c hodd hlo hcmem) hodd hhi hg\n")
    f.write("end JSP000780.Finite\n")
waves.append(["Mixed445"])

with open(f"{BASE}/waves_mixed445.json", "w") as f:
    json.dump(waves, f, indent=2)

print(f"Generated Mixed445 in {time.time()-t0:.2f}s:")
print(f"  f4_hi={len(f4_hi)} (odd={len(hi_odds)}, even={len(hi_evens)}), f5_hi_odd={len(f5_hi_odd)}, true_hits={true_hits}")
print(f"  dcov_tuples={tot_tuples}, dcov_mods={len(dcov_mods)}")
print(f"  rows={tot_rows}, hits={tot_hits}")
print(f"  waves: {[len(w) for w in waves]} (total {sum(len(w) for w in waves)} modules)")
