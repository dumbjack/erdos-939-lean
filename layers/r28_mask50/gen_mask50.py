#!/usr/bin/env python3
"""Generate pure-kernel Lean 4 Mask50 (4-full < 2^50) sieve modules (mod 48, M = 800119)."""
import json, os, shutil, time

BASE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(BASE, "src")
os.makedirs(SRC, exist_ok=True)

# Clean old generated Mask50*.lean (keep Mask50Core.lean and Mask50Closure.lean)
for fn in os.listdir(SRC):
    if fn.startswith("Mask50") and fn.endswith(".lean") and fn not in ("Mask50Core.lean", "Mask50Closure.lean"):
        os.remove(os.path.join(SRC, fn))

LIMIT = 1 << 50  # 1125899906842624
B4, B5, B6, B7 = 5792, 1023, 322, 141
assert (B4 + 1) ** 4 >= LIMIT and B4 ** 4 < LIMIT
assert (B5 + 1) ** 5 >= LIMIT and B5 ** 5 < LIMIT
assert (B6 + 1) ** 6 >= LIMIT and B6 ** 6 < LIMIT
assert (B7 + 1) ** 7 >= LIMIT and B7 ** 7 < LIMIT

M = 800119
M2 = 65521
MAX_HITS_CHUNK = 2200
MAX_ROWS_CHUNK = 180
EVOK_STEP = 2500

HDR = """set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
"""

t0 = time.time()

# 1. Enumerate all 4-full < 2^50
sieve = bytearray(b"\x01") * (B4 + 2)
sieve[0] = sieve[1] = 0
for i in range(2, int((B4 + 1) ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i : B4 + 2 : i] = b"\x00" * ((B4 + 1 - i * i) // i + 1)
primes = [i for i, v in enumerate(sieve) if v]

nums = []
def gen(idx, cur):
    nums.append(cur)
    for j in range(idx, len(primes)):
        p = primes[j]
        p4 = p ** 4
        if cur * p4 >= LIMIT:
            break
        v = cur * p4
        while v < LIMIT:
            gen(j + 1, v)
            v *= p
gen(0, 1)
nums.sort()
odds = [x for x in nums if x & 1]
evens = [x for x in nums if not (x & 1)]
evs = [[x for x in evens if x % 3 == r3] for r3 in range(3)]
b48 = {k: [x for x in odds if x % 48 == k] for k in range(1, 48, 2)}
odd_keys = list(range(1, 48, 2))

assert len(nums) == 41336 and len(odds) == 10734 and len(evens) == 30602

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

waves = [["Mask50Core"]]

# Wave 1: Pure SearchTree files (no 800k-bit masks!)
w1 = []
for r3 in range(3):
    mod = f"Mask50ETree{r3}"
    w1.append(mod)
    with open(f"{SRC}/{mod}.lean", "w") as f:
        f.write(f"import Mask50Core\nnamespace JSP000780.Finite\n{HDR}\n")
        f.write(f"def m50E{r3} : SearchTree := {build_st(evs[r3])}\n")
        f.write("end JSP000780.Finite\n")

w1.append("Mask50OTrees")
with open(f"{SRC}/Mask50OTrees.lean", "w") as f:
    f.write(f"import Mask50Core\nnamespace JSP000780.Finite\n{HDR}\n")
    for k in odd_keys:
        f.write(f"def m50O{k} : SearchTree := {build_st(b48[k])}\n")
    f.write("def m50O : Nat → SearchTree\n")
    for k in odd_keys:
        f.write(f"  | {k} => m50O{k}\n")
    f.write("  | _ => SearchTree.empty\n")
    f.write("end JSP000780.Finite\n")
waves.append(w1)

# Wave 2: Mask50Trees (combines E0..E2 and O) + Mask50Ev0..2 (800k-bit even masks)
with open(f"{SRC}/Mask50Trees.lean", "w") as f:
    f.write("import Mask50ETree0\nimport Mask50ETree1\nimport Mask50ETree2\nimport Mask50OTrees\n")
    f.write("namespace JSP000780.Finite\n")
    f.write("def m50E : Nat → SearchTree\n  | 0 => m50E0\n  | 1 => m50E1\n  | 2 => m50E2\n  | _ => SearchTree.empty\n")
    f.write("end JSP000780.Finite\n")

em_vals = []
for r3 in range(3):
    em = 0
    em2 = 0
    for x in evs[r3]:
        em |= 1 << (x % M)
        em2 |= 1 << (x % M2)
    em_vals.append(em)
    mod = f"Mask50Ev{r3}"
    with open(f"{SRC}/{mod}.lean", "w") as f:
        f.write(f"import Mask50ETree{r3}\nnamespace JSP000780.Finite\n{HDR}\n")
        f.write(f"def m50em{r3} : Nat := 0x{em:x}\n")
        f.write(f"def m50em2_{r3} : Nat := 0x{em2:x}\n")
        f.write(f"def m50efast{r3} (n : Nat) : Bool := evenFast {M2} m50em2_{r3} m50E{r3} n\n")
        f.write(f"def m50ev{r3} (n : Nat) : Bool := maskedEven {M} m50em{r3} m50efast{r3} n\n")
        f.write("end JSP000780.Finite\n")

waves.append(["Mask50Trees", "Mask50Ev0", "Mask50Ev1", "Mask50Ev2"])

# Wave 3: 24 odd bucket modules (bm, KeyTree, bucketOK) + 13 evenMaskOK slice checks
w3 = []
bm_vals = {}
for k in odd_keys:
    bm = 0
    ktp = []
    seen = set()
    for x in b48[k]:
        r = x % M
        assert r not in seen, f"Collision in bucket {k} at M={M}!"
        seen.add(r)
        bm |= 1 << r
        ktp.append((r, x))
    ktp.sort()
    bm_vals[k] = bm
    mod = f"Mask50B{k}"
    w3.append(mod)
    with open(f"{SRC}/{mod}.lean", "w") as f:
        f.write(f"import Mask50OTrees\nnamespace JSP000780.Finite\n{HDR}\n")
        f.write(f"def m50bm{k} : Nat := 0x{bm:x}\n")
        f.write(f"def m50K{k} : KeyTree := {build_kt(ktp)}\n")
        f.write(f"theorem m50bucket{k} : bucketOK {M} m50bm{k} m50K{k} m50O{k}.values = true :=\n")
        f.write(f"  bucketOKFast_sound (by decide)\n")
        f.write("end JSP000780.Finite\n")

evok_chunks = {0: [], 1: [], 2: []}
for r3 in range(3):
    n_ev = len(evs[r3])
    n_ch = (n_ev + EVOK_STEP - 1) // EVOK_STEP
    for i in range(n_ch):
        mod = f"Mask50EvOK{r3}_{i}"
        w3.append(mod)
        evok_chunks[r3].append(mod)
        with open(f"{SRC}/{mod}.lean", "w") as f:
            f.write(f"import Mask50Ev{r3}\nnamespace JSP000780.Finite\n{HDR}\n")
            f.write(f"theorem m50evok{r3}_{i} : evenMaskOK {M} {M2} m50em{r3} m50em2_{r3} ((m50E{r3}.values.drop {i * EVOK_STEP}).take {EVOK_STEP}) = true := by decide\n")
            f.write("end JSP000780.Finite\n")
waves.append(w3)

# Wave 4: Coverage chunks (fast_cover48_split, T = 4)
def count_fastXY(x, y):
    if x == 0 or y == 0:
        return 0
    p2 = (x ** 4) * (y ** 5)
    if p2 >= LIMIT:
        return 0
    cnt = 0
    for z in range(1, B6 + 1):
        p3 = p2 * (z ** 6)
        if p3 >= LIMIT:
            break
        for w in range(1, B7 + 1):
            if p3 * (w ** 7) >= LIMIT:
                break
            cnt += 1
    return cnt

def count_fastAt(x):
    if x == 0:
        return 0
    p1 = x ** 4
    if p1 >= LIMIT:
        return 0
    cnt = 0
    for y in range(1, B5 + 1):
        p2 = p1 * (y ** 5)
        if p2 >= LIMIT:
            break
        for z in range(1, B6 + 1):
            p3 = p2 * (z ** 6)
            if p3 >= LIMIT:
                break
            for w in range(1, B7 + 1):
                if p3 * (w ** 7) >= LIMIT:
                    break
                cnt += 1
    return cnt

COV_TARGET = 2500
COV_MAX_SPAN = 256
T_SPLIT = 4
cov_mods = []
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
        mod = f"Mask50CovX{x}Y{idx}"
        cov_mods.append(mod)
        with open(f"{SRC}/{mod}.lean", "w") as f:
            f.write(f"import Mask50Trees\nnamespace JSP000780.Finite\n{HDR}\n")
            f.write(f"theorem m50cX{x}Y{idx} : (List.range' {st} {ln}).all (fun y => (fastXY {LIMIT} {B6} {B7} {x} y).all (covered48 m50E m50O)) = true := by decide\n")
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
    mod = f"Mask50Cov{idx}"
    cov_mods.append(mod)
    with open(f"{SRC}/{mod}.lean", "w") as f:
        f.write(f"import Mask50Trees\nnamespace JSP000780.Finite\n{HDR}\n")
        f.write(f"theorem m50c{idx} : (List.range' {st} {ln}).all (fun x => (fastAt {LIMIT} {B5} {B6} {B7} x).all (covered48 m50E m50O)) = true := by decide\n")
        f.write("end JSP000780.Finite\n")

waves.append(cov_mods)

# Wave 5: Sum & Diff mask-sieve chunks
maskM = (1 << M) - 1
ev_set = set(evens)
def get_hits(em, bm, shift):
    rot = ((em >> shift) | ((em << (M - shift)) & maskM)) if shift else em
    inter = bm & rot
    js = []
    while inter:
        lsb = inter & -inter
        js.append(lsb.bit_length() - 1)
        inter ^= lsb
    return js

chunk_mods = []
sum_pairs_info = []   # (ka, kb, r_row, r_col, r3e, chunk_mod_list)
diff_pairs_info = []  # (ka, kc, r3e, chunk_mod_list)
total_hits = 0
total_rows = 0

def emit_chunks(kind, r_row, r_col, r3e):
    global total_hits, total_rows
    em = em_vals[r3e]
    bm = bm_vals[r_col]
    rows_arr = b48[r_row]
    cur = []
    cur_hits = 0
    mods = []
    def flush():
        nonlocal cur, cur_hits
        idx = len(mods)
        tag = f"{'S' if kind == 'sum' else 'D'}{r_row}_{r_col}_{idx}"
        mod = f"Mask50{tag}"
        mods.append(mod)
        chunk_mods.append(mod)
        items = [f"({a}, [{','.join(map(str, js))}])" for a, js in cur]
        fn = "allSumCerts" if kind == "sum" else "allDiffCerts"
        with open(f"{SRC}/{mod}.lean", "w") as f:
            f.write(f"import Mask50Ev{r3e}\nimport Mask50B{r_col}\nnamespace JSP000780.Finite\n{HDR}\n")
            f.write(f"def m50r{tag} : List (Nat × List Nat) := [{','.join(items)}]\n")
            f.write(f"theorem m50h{tag} : {fn} {M} m50em{r3e} m50bm{r_col} m50efast{r3e} m50K{r_col} m50r{tag} = true := by decide\n")
            f.write("end JSP000780.Finite\n")
        cur = []
        cur_hits = 0
    for a in rows_arr:
        shift = (a % M) if kind == "sum" else ((M - (a % M)) % M)
        js = get_hits(em, bm, shift)
        total_hits += len(js)
        total_rows += 1
        if cur and (cur_hits + len(js) > MAX_HITS_CHUNK or len(cur) >= MAX_ROWS_CHUNK):
            flush()
        cur.append((a, js))
        cur_hits += len(js)
    if cur:
        flush()
    return mods

# Verify 0 true coprime hits in Python while generating? (Quick sanity already done; double-check!)
for ka in odd_keys:
    for kb in odd_keys:
        if ka >= kb:
            continue
        if (ka + kb) % 16 != 0:
            continue
        if ka % 3 == 0 and kb % 3 == 0:
            continue
        r3e = (ka + kb) % 3
        if len(b48[ka]) <= len(b48[kb]):
            r_row, r_col = ka, kb
        else:
            r_row, r_col = kb, ka
        mods = emit_chunks("sum", r_row, r_col, r3e)
        sum_pairs_info.append((ka, kb, r_row, r_col, r3e, mods))

for ka in odd_keys:
    for kc in odd_keys:
        if ka % 16 != kc % 16:
            continue
        if ka % 3 == 0 and kc % 3 == 0:
            continue
        r3e = (kc - ka) % 3
        mods = emit_chunks("diff", ka, kc, r3e)
        diff_pairs_info.append((ka, kc, r3e, mods))

waves.append(chunk_mods)

# Wave 6: Assemble EvOK, Cov, and per-pair Scans (plus bucket-grouped scan files so Mask50.lean stays tiny)
w6 = []
# Mask50EvOK
w6.append("Mask50EvOK")
with open(f"{SRC}/Mask50EvOK.lean", "w") as f:
    for r3 in range(3):
        for m in evok_chunks[r3]:
            f.write(f"import {m}\n")
    f.write(f"import Mask50Trees\nnamespace JSP000780.Finite\n{HDR}\n")
    for r3 in range(3):
        n_ch = len(evok_chunks[r3])
        f.write(f"theorem m50evok{r3} : evenMaskOK {M} {M2} m50em{r3} m50em2_{r3} m50E{r3}.values = true := by\n")
        f.write(f"  refine evenMaskOK_of_chunks {EVOK_STEP} (by decide) {n_ch} (by decide) fun i hi => ?_\n")
        for i in range(n_ch - 1):
            f.write(f"  by_cases h{i} : i = {i}\n  · subst h{i}; exact m50evok{r3}_{i}\n")
        f.write(f"  have hlast : i = {n_ch - 1} := by omega\n  subst hlast; exact m50evok{r3}_{n_ch - 1}\n\n")
    f.write("def m50Em : Nat → Nat → Bool\n  | 0 => m50ev0\n  | 1 => m50ev1\n  | 2 => m50ev2\n  | _ => fun _ => false\n\n")
    f.write("theorem m50hEm : ∀ r3 n, r3 < 3 → (m50E r3).has n = true → m50Em r3 n = true := by\n")
    f.write("  intro r3 n hr h\n")
    f.write("  match r3 with\n")
    for r3 in range(3):
        f.write(f"  | {r3} => exact even_mem_to_masked m50evok{r3} h\n")
    f.write("  | _ + 3 => omega\n")
    f.write("end JSP000780.Finite\n")

# Mask50Cov
w6.append("Mask50Cov")
with open(f"{SRC}/Mask50Cov.lean", "w") as f:
    for m in cov_mods:
        f.write(f"import {m}\n")
    f.write(f"namespace JSP000780.Finite\n{HDR}\n")
    for x in range(T_SPLIT):
        rs = small_ranges[x]
        f.write(f"theorem m50covX{x} : ∀ y, y ≤ {B5} → (fastXY {LIMIT} {B6} {B7} {x} y).all (covered48 m50E m50O) = true := by\n")
        f.write("  intro y hy\n")
        for idx, (st, ln) in enumerate(rs[:-1]):
            f.write(f"  by_cases h{idx} : y < {st + ln}\n  · exact List.all_eq_true.mp m50cX{x}Y{idx} y (List.mem_range'_1.mpr (by omega))\n")
        f.write(f"  exact List.all_eq_true.mp m50cX{x}Y{len(rs)-1} y (List.mem_range'_1.mpr (by omega))\n\n")
    f.write(f"theorem m50small : ∀ x, x < {T_SPLIT} → x ≤ {B4} → ∀ y, y ≤ {B5} → (fastXY {LIMIT} {B6} {B7} x y).all (covered48 m50E m50O) = true := by\n")
    f.write("  intro x ht hx y hy\n")
    for x in range(T_SPLIT - 1):
        f.write(f"  by_cases h{x} : x = {x}\n  · subst h{x}; exact m50covX{x} y hy\n")
    f.write(f"  have hlast : x = {T_SPLIT - 1} := by omega\n  subst hlast; exact m50covX{T_SPLIT - 1} y hy\n\n")
    f.write(f"theorem m50large : ∀ x, {T_SPLIT} ≤ x → x ≤ {B4} → (fastAt {LIMIT} {B5} {B6} {B7} x).all (covered48 m50E m50O) = true := by\n")
    f.write("  intro x ht hx\n")
    for idx, (st, ln) in enumerate(large_ranges[:-1]):
        f.write(f"  by_cases h{idx} : x < {st + ln}\n  · exact List.all_eq_true.mp m50c{idx} x (List.mem_range'_1.mpr (by omega))\n")
    f.write(f"  exact List.all_eq_true.mp m50c{len(large_ranges)-1} x (List.mem_range'_1.mpr (by omega))\n\n")
    f.write(f"theorem m50complete : ∀ n, ProductRep n → n < {LIMIT} → covered48 m50E m50O n = true :=\n")
    f.write(f"  fast_cover48_split (T := {T_SPLIT}) (B4 := {B4}) (by decide) (by decide) (by decide) (by decide) m50small m50large\n")
    f.write("end JSP000780.Finite\n")

# Pair scan modules (one per pair for clean parallel proof of flatMap equality + allCerts assembly)
sum_scan_mods = []
for ka, kb, r_row, r_col, r3e, mods in sum_pairs_info:
    smod = f"Mask50ScanS{ka}_{kb}"
    w6.append(smod)
    sum_scan_mods.append((ka, kb, r_row, r_col, r3e, smod))
    with open(f"{SRC}/{smod}.lean", "w") as f:
        for m in mods:
            f.write(f"import {m}\n")
        f.write(f"namespace JSP000780.Finite\n{HDR}\n")
        rlist = ", ".join(m.replace("Mask50", "m50r", 1) for m in mods)
        f.write(f"theorem m50s_{r_row}_{r_col} : sumRows m50ev{r3e} m50O{r_row}.values m50O{r_col}.values = true := by\n")
        f.write(f"  refine sumRows_of_sublist_eq (as' := [{rlist}].flatMap (List.map Prod.fst)) (by decide) ?_\n")
        f.write(f"  refine sumRows_of_cert_chunks (by decide) m50bucket{r_col} [{rlist}] ?_\n")
        f.write("  intro c hc\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc\n")
        if len(mods) == 1:
            hname = mods[0].replace("Mask50", "m50h", 1)
            f.write(f"  subst hc; exact {hname}\n")
        else:
            f.write("  rcases hc with " + " | ".join("rfl" for _ in mods) + "\n")
            for m in mods:
                hname = m.replace("Mask50", "m50h", 1)
                f.write(f"  · exact {hname}\n")
        f.write("end JSP000780.Finite\n")

diff_scan_mods = []
for ka, kc, r3e, mods in diff_pairs_info:
    dmod = f"Mask50ScanD{ka}_{kc}"
    w6.append(dmod)
    diff_scan_mods.append((ka, kc, r3e, dmod))
    with open(f"{SRC}/{dmod}.lean", "w") as f:
        for m in mods:
            f.write(f"import {m}\n")
        f.write(f"namespace JSP000780.Finite\n{HDR}\n")
        rlist = ", ".join(m.replace("Mask50", "m50r", 1) for m in mods)
        f.write(f"theorem m50d_{ka}_{kc} : diffRows m50ev{r3e} m50O{ka}.values m50O{kc}.values = true := by\n")
        f.write(f"  refine diffRows_of_sublist_eq (as' := [{rlist}].flatMap (List.map Prod.fst)) (by decide) ?_\n")
        f.write(f"  refine diffRows_of_cert_chunks (by decide) m50bucket{kc} [{rlist}] ?_\n")
        f.write("  intro c hc\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc\n")
        if len(mods) == 1:
            hname = mods[0].replace("Mask50", "m50h", 1)
            f.write(f"  subst hc; exact {hname}\n")
        else:
            f.write("  rcases hc with " + " | ".join("rfl" for _ in mods) + "\n")
            for m in mods:
                hname = m.replace("Mask50", "m50h", 1)
                f.write(f"  · exact {hname}\n")
        f.write("end JSP000780.Finite\n")

waves.append(w6)

# Wave 7: Final Mask50.lean
with open(f"{SRC}/Mask50.lean", "w") as f:
    f.write("import Mask50EvOK\nimport Mask50Cov\n")
    for _, _, _, _, _, smod in sum_scan_mods:
        f.write(f"import {smod}\n")
    for _, _, _, dmod in diff_scan_mods:
        f.write(f"import {dmod}\n")
    f.write(f"namespace JSP000780.Finite\n{HDR}\n")
    f.write("theorem m50sAll : ∀ ka kb, ka < 48 → kb < 48 → ka % 2 = 1 → kb % 2 = 1 →\n")
    f.write("    (ka + kb) % 16 = 0 → ¬ (ka % 3 = 0 ∧ kb % 3 = 0) → ka < kb →\n")
    f.write("    sumRows (m50Em ((ka + kb) % 3)) (m50O ka).values (m50O kb).values = true ∨\n")
    f.write("    sumRows (m50Em ((ka + kb) % 3)) (m50O kb).values (m50O ka).values = true := by\n")
    f.write("  intro ka kb hka hkb hoa hob h16 hn3 hlt\n")
    sa_keys = sorted({x[0] for x in sum_scan_mods})
    f.write("  have hkas : " + " ∨ ".join(f"ka = {k}" for k in sa_keys) + " := by omega\n")
    f.write("  rcases hkas with " + " | ".join("rfl" for _ in sa_keys) + "\n")
    for ka in sa_keys:
        kbs = [(kb, r_row, r_col) for ka2, kb, r_row, r_col, _, _ in sum_scan_mods if ka2 == ka]
        if len(kbs) == 1:
            kb, r_row, r_col = kbs[0]
            side = "Or.inl" if r_row == ka else "Or.inr"
            f.write(f"  · have h1 : kb = {kb} := by omega\n    subst h1; exact {side} m50s_{r_row}_{r_col}\n")
        else:
            f.write("  · have hkbs : " + " ∨ ".join(f"kb = {kb}" for kb, _, _ in kbs) + " := by omega\n")
            f.write("    rcases hkbs with " + " | ".join("rfl" for _ in kbs) + "\n")
            for kb, r_row, r_col in kbs:
                side = "Or.inl" if r_row == ka else "Or.inr"
                f.write(f"    · exact {side} m50s_{r_row}_{r_col}\n")
    f.write("\n")

    f.write("theorem m50dAll : ∀ ka kc, ka < 48 → kc < 48 → ka % 2 = 1 → kc % 2 = 1 →\n")
    f.write("    ka % 16 = kc % 16 → ¬ (ka % 3 = 0 ∧ kc % 3 = 0) →\n")
    f.write("    diffRows (m50Em ((kc + 48 - ka) % 3)) (m50O ka).values (m50O kc).values = true := by\n")
    f.write("  intro ka kc hka hkc hoa hoc h16 hn3\n")
    da_keys = sorted({x[0] for x in diff_scan_mods})
    f.write("  have hkas : " + " ∨ ".join(f"ka = {k}" for k in da_keys) + " := by omega\n")
    f.write("  rcases hkas with " + " | ".join("rfl" for _ in da_keys) + "\n")
    for ka in da_keys:
        kcs = [kc for ka2, kc, _, _ in diff_scan_mods if ka2 == ka]
        f.write("  · have hkcs : " + " ∨ ".join(f"kc = {kc}" for kc in kcs) + " := by omega\n")
        f.write("    rcases hkcs with " + " | ".join("rfl" for _ in kcs) + "\n")
        for kc in kcs:
            f.write(f"    · exact m50d_{ka}_{kc}\n")
    f.write("\n")

    f.write("private theorem productRep_pos' {n : Nat} (h : ProductRep n) : 0 < n := by\n")
    f.write("  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := h\n")
    f.write("  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos\n")
    f.write("    (Nat.pow_pos hx) (Nat.pow_pos hy)) (Nat.pow_pos hz)) (Nat.pow_pos hw)\n\n")

    f.write(f"theorem mask_bounded_product_no_coprime_sum50 (a b c : Nat)\n")
    f.write(f"    (ha : ProductRep a) (hb : ProductRep b) (hc : ProductRep c)\n")
    f.write(f"    (hlt : c < {LIMIT}) (hg : a.gcd b = 1) : a + b ≠ c := by\n")
    f.write("  intro he\n")
    f.write(f"  exact residue48_no_coprime_sum m50E m50O m50Em m50hEm m50sAll m50dAll\n")
    f.write(f"    (m50complete a ha (by omega)) (m50complete b hb (by omega)) (m50complete c hc hlt)\n")
    f.write(f"    (productRep_pos' ha) (productRep_pos' hb) hg he\n")
    f.write("end JSP000780.Finite\n")
waves.append(["Mask50"])

with open(f"{BASE}/waves.json", "w") as f:
    json.dump(waves, f, indent=2)

print(f"Generated Mask50 in {time.time()-t0:.2f}s:")
print(f"  tuples={tot_tuples}, cov_mods={len(cov_mods)}")
print(f"  sum_pairs={len(sum_pairs_info)}, diff_pairs={len(diff_pairs_info)}")
print(f"  total_rows={total_rows}, total_hits={total_hits}, chunk_mods={len(chunk_mods)}")
print(f"  waves: {[len(w) for w in waves]} (total {sum(len(w) for w in waves)} modules)")
