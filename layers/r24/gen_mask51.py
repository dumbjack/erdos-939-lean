#!/usr/bin/env python3
import math
import os
import json
from collections import defaultdict

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "src")
os.makedirs(OUT, exist_ok=True)

L = 1 << 51  # 2251799813685248
B5, B6, B7, B8, B9 = 1176, 362, 156, 82, 50
assert (B5 + 1) ** 5 >= L and B5 ** 5 < L
assert (B6 + 1) ** 6 >= L and B6 ** 6 < L
assert (B7 + 1) ** 7 >= L and B7 ** 7 < L
assert (B8 + 1) ** 8 >= L and B8 ** 8 < L
assert (B9 + 1) ** 9 >= L and B9 ** 9 < L

HEADER = """namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000
"""

FOOTER = "\nend JSP000780.Finite\n"

def write_file(name, content):
    with open(os.path.join(OUT, f"{name}.lean"), "w") as f:
        f.write(content)

# 1. Generate all 5-full numbers < 2^51
def gen_5full(limit):
    max_p = int(limit ** (1 / 5)) + 2
    sieve = bytearray(b"\x01") * (max_p + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(max_p ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : limit if False else max_p + 1 : i] = b"\x00" * len(sieve[i * i : max_p + 1 : i])
    primes = [i for i, v in enumerate(sieve) if v]
    res = []
    def dfs(idx, cur):
        res.append(cur)
        for i in range(idx, len(primes)):
            p = primes[i]
            pk = p ** 5
            if cur * pk >= limit:
                break
            v = cur * pk
            while v < limit:
                dfs(i + 1, v)
                v *= p
    dfs(0, 1)
    res.sort()
    return res

xs = gen_5full(L)
odds_by_r = {r: [] for r in range(1, 32, 2)}
evens = []
for x in xs:
    if x % 2 == 0:
        assert x % 32 == 0
        evens.append(x)
    else:
        odds_by_r[x % 32].append(x)

print(f"Generated {len(xs)} 5-full < 2^51: {sum(len(v) for v in odds_by_r.values())} odd, {len(evens)} even")

# 2. Choose modulus M >= 200000 with unique residues in every odd bucket mod 32
M = 200003
while True:
    ok = True
    for r, vals in odds_by_r.items():
        s = {x % M for x in vals}
        if len(s) != len(vals):
            ok = False
            break
    if ok:
        break
    M += 2

M2 = 65521
print(f"Chosen M = {M}, M2 = {M2}")

em = 0
for e in evens:
    em |= 1 << (e % M)
em2 = 0
for e in evens:
    em2 |= 1 << (e % M2)

# Helper to emit balanced SearchTree with sub-definitions at depth <= split_depth
def emit_search_tree(prefix, vals, split_depth=4):
    defs = []
    def build(arr, name, depth):
        if not arr:
            return ".empty"
        mid = len(arr) // 2
        if depth < split_depth and len(arr) > 31:
            lname = name + "l"
            rname = name + "r"
            lexpr = build(arr[:mid], lname, depth + 1)
            rexpr = build(arr[mid + 1 :], rname, depth + 1)
            if lexpr != ".empty":
                defs.append(f"def {lname} : SearchTree := {lexpr}\n")
                lref = lname
            else:
                lref = ".empty"
            if rexpr != ".empty":
                defs.append(f"def {rname} : SearchTree := {rexpr}\n")
                rref = rname
            else:
                rref = ".empty"
            return f"(.node {arr[mid]} {lref} {rref})"
        else:
            l = build(arr[:mid], "", depth + 1)
            r = build(arr[mid + 1 :], "", depth + 1)
            return f"(.node {arr[mid]} {l} {r})"
    root_expr = build(vals, prefix, 0)
    defs.append(f"def {prefix} : SearchTree := {root_expr}\n")
    return "\n".join(defs)

# Helper to emit balanced KeyTree from sorted list of (key, value)
def emit_key_tree(prefix, items, split_depth=3):
    defs = []
    def build(arr, name, depth):
        if not arr:
            return ".empty"
        mid = len(arr) // 2
        k, v = arr[mid]
        if depth < split_depth and len(arr) > 31:
            lname = name + "l"
            rname = name + "r"
            lexpr = build(arr[:mid], lname, depth + 1)
            rexpr = build(arr[mid + 1 :], rname, depth + 1)
            if lexpr != ".empty":
                defs.append(f"def {lname} : KeyTree := {lexpr}\n")
                lref = lname
            else:
                lref = ".empty"
            if rexpr != ".empty":
                defs.append(f"def {rname} : KeyTree := {rexpr}\n")
                rref = rname
            else:
                rref = ".empty"
            return f"(.node {k} {v} {lref} {rref})"
        else:
            l = build(arr[:mid], "", depth + 1)
            r = build(arr[mid + 1 :], "", depth + 1)
            return f"(.node {k} {v} {l} {r})"
    root_expr = build(items, prefix, 0)
    defs.append(f"def {prefix} : KeyTree := {root_expr}\n")
    return "\n".join(defs)

# 3. Mask51EvenTree & Mask51EvenMask
write_file("Mask51EvenTree", "import FiveFullCore\n\n" + HEADER + "\n" + emit_search_tree("m51E", evens, split_depth=6) + FOOTER)
write_file("Mask51EvenMask", f"""import Mask51EvenTree

{HEADER}
def m51M : Nat := {M}
def m51M2 : Nat := {M2}
def m51em : Nat := {hex(em)}
def m51em2 : Nat := {hex(em2)}

def m51EFast (n : Nat) : Bool := bitAt m51em2 (n % m51M2) && m51E.has n
def m51ev : Nat → Bool := maskedEven m51M m51em m51EFast
{FOOTER}""")

# 4. Odd buckets
bms = {}
for r in range(1, 32, 2):
    vals = odds_by_r[r]
    bm = 0
    kv = []
    for x in vals:
        j = x % M
        bm |= 1 << j
        kv.append((j, x))
    kv.sort()
    bms[r] = bm
    body = emit_search_tree(f"m51O{r}", vals, split_depth=2) + "\n"
    body += emit_key_tree(f"m51K{r}", kv, split_depth=2) + "\n"
    body += f"def m51bm{r} : Nat := {hex(bm)}\n"
    write_file(f"Mask51Odd{r}", "import FiveFullCore\n\n" + HEADER + "\n" + body + FOOTER)

# 5. Mask51Data
data_imports = "import Mask51EvenMask\n" + "".join(f"import Mask51Odd{r}\n" for r in range(1, 32, 2))
cases_str = "".join(f"  | {r} => m51O{r}\n" for r in range(1, 32, 2))
write_file("Mask51Data", f"""{data_imports}
{HEADER}
def m51O : Nat → SearchTree
{cases_str}  | _ => .empty
{FOOTER}""")

# 6. Bucket verification files
bucket_mods = []
for r in range(1, 32, 2):
    name = f"Mask51Bucket{r}"
    bucket_mods.append(name)
    write_file(name, f"""import Mask51Data

{HEADER}
theorem m51bucket{r} : bucketOK m51M m51bm{r} m51K{r} m51O{r}.values = true := by decide
{FOOTER}""")

def bits_of(mask):
    res = []
    while mask:
        lsb = mask & -mask
        res.append(lsb.bit_length() - 1)
        mask ^= lsb
    return res

def rotateR(m, k):
    return (m >> k) | (m << (M - k))

# 7. Sum & diff row certificate chunks
CHUNK_ROWS = 45
chunk_mods = []
sum_chunks_by_r = {}
diff_chunks_by_r = {}
evens_set = set(evens)
total_shortlist = 0

for r in range(1, 16, 2):
    r2 = 32 - r
    bm_target = bms[r2]
    rows = []
    for a in odds_by_r[r]:
        k = a % M
        mask = bm_target & rotateR(em, k)
        js = bits_of(mask)
        total_shortlist += len(js)
        rows.append((a, js))
    cnames = []
    for ci in range(0, len(rows), CHUNK_ROWS):
        idx = ci // CHUNK_ROWS
        sub = rows[ci : ci + CHUNK_ROWS]
        mname = f"Mask51S{r}C{idx}"
        cnames.append(mname)
        chunk_mods.append(mname)
        lit = "[" + ", ".join(f"({a}, [{', '.join(map(str, js))}])" for a, js in sub) + "]"
        write_file(mname, f"""import Mask51Data

{HEADER}
def m51s{r}rows{idx} : List (Nat × List Nat) := {lit}

theorem m51s{r}check{idx} : allSumCerts m51M m51em m51bm{r2} m51EFast m51K{r2} m51s{r}rows{idx} = true := by decide
{FOOTER}""")
    sum_chunks_by_r[r] = cnames

for r in range(1, 32, 2):
    bm_target = bms[r]
    rows = []
    for a in odds_by_r[r]:
        k = (M - a % M) % M
        mask = bm_target & rotateR(em, k)
        js = bits_of(mask)
        total_shortlist += len(js)
        rows.append((a, js))
    cnames = []
    for ci in range(0, len(rows), CHUNK_ROWS):
        idx = ci // CHUNK_ROWS
        sub = rows[ci : ci + CHUNK_ROWS]
        mname = f"Mask51D{r}C{idx}"
        cnames.append(mname)
        chunk_mods.append(mname)
        lit = "[" + ", ".join(f"({a}, [{', '.join(map(str, js))}])" for a, js in sub) + "]"
        write_file(mname, f"""import Mask51Data

{HEADER}
def m51d{r}rows{idx} : List (Nat × List Nat) := {lit}

theorem m51d{r}check{idx} : allDiffCerts m51M m51em m51bm{r} m51EFast m51K{r} m51d{r}rows{idx} = true := by decide
{FOOTER}""")
    diff_chunks_by_r[r] = cnames

print(f"Generated {len(chunk_mods)} sum/diff chunk files, total shortlist entries = {total_shortlist}")

def chain_append(fn, base_expr, names):
    expr = base_expr
    for n in reversed(names):
        expr = f"({fn} {n} {expr})"
    return expr

# 8. Scan assembly modules (one per odd r < 32)
scan_mods = []
for r in range(1, 32, 2):
    sname = f"Mask51Scan{r}"
    scan_mods.append(sname)
    imps = [f"Mask51Bucket{r}"]
    if r < 16:
        imps.append(f"Mask51Bucket{32 - r}")
        imps.extend(sum_chunks_by_r[r])
    imps.extend(diff_chunks_by_r[r])
    imp_str = "".join(f"import {m}\n" for m in imps)
    body = ""
    if r < 16:
        r2 = 32 - r
        k = len(sum_chunks_by_r[r])
        rlist = ", ".join(f"m51s{r}rows{i}" for i in range(k))
        clist = [f"m51s{r}check{i}" for i in range(k)]
        base = f"(show allSumCerts m51M m51em m51bm{r2} m51EFast m51K{r2} [] = true from rfl)"
        body += f"""
def m51s{r}rows : List (Nat × List Nat) := [{rlist}].flatten

theorem m51s{r}checks : allSumCerts m51M m51em m51bm{r2} m51EFast m51K{r2} m51s{r}rows = true := by
  exact {chain_append("sumCert_append", base, clist)}

theorem m51s{r}rowmap : m51s{r}rows.map Prod.fst = m51O{r}.values := by decide

theorem m51s{r} : sumRows m51ev (m51O {r}).values (m51O {r2}).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m51M) m51bucket{r2} m51s{r}checks
  rw [m51s{r}rowmap] at h
  exact h
"""
    kd = len(diff_chunks_by_r[r])
    drlist = ", ".join(f"m51d{r}rows{i}" for i in range(kd))
    dclist = [f"m51d{r}check{i}" for i in range(kd)]
    dbase = f"(show allDiffCerts m51M m51em m51bm{r} m51EFast m51K{r} [] = true from rfl)"
    body += f"""
def m51d{r}rows : List (Nat × List Nat) := [{drlist}].flatten

theorem m51d{r}checks : allDiffCerts m51M m51em m51bm{r} m51EFast m51K{r} m51d{r}rows = true := by
  exact {chain_append("diffCert_append", dbase, dclist)}

theorem m51d{r}rowmap : m51d{r}rows.map Prod.fst = m51O{r}.values := by decide

theorem m51d{r} : diffRows m51ev (m51O {r}).values (m51O {r}).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket{r} m51d{r}checks
  rw [m51d{r}rowmap] at h
  exact h
"""
    write_file(sname, imp_str + "\n" + HEADER + body + FOOTER)

# 9. Coverage chunks (balanced by exact tuple count)
def count_xy(x, y):
    if x == 0 or y == 0:
        return 0
    p6 = (x ** 5) * (y ** 6)
    if p6 >= L:
        return 0
    c = 0
    for z in range(1, B7 + 1):
        p7 = p6 * (z ** 7)
        if p7 >= L:
            break
        for w in range(1, B8 + 1):
            p8 = p7 * (w ** 8)
            if p8 >= L:
                break
            for t in range(1, B9 + 1):
                if p8 * (t ** 9) >= L:
                    break
                c += 1
    return c

T = 4
TARGET_TUPLES = 550
cov_mods = []
small_ranges = {}  # x -> list of (start, count, modname, thmname)

for x in range(T):
    ranges = []
    start = 0
    acc = 0
    idx = 0
    for y in range(B6 + 1):
        w = count_xy(x, y)
        if y > start and (acc + w > TARGET_TUPLES or y - start >= 128):
            mname = f"Mask51CovX{x}Y{idx}"
            tname = f"m51cX{x}Y{idx}"
            cnt = y - start
            ranges.append((start, cnt, mname, tname))
            cov_mods.append(mname)
            write_file(mname, f"""import Mask51Data

{HEADER}
theorem {tname} : (List.range' {start} {cnt}).all (fun y => (fastXY5 {L} {B7} {B8} {B9} {x} y).all (covered5 m51ev m51O)) = true := by decide
{FOOTER}""")
            start = y
            acc = 0
            idx += 1
        acc += w
    if start <= B6:
        mname = f"Mask51CovX{x}Y{idx}"
        tname = f"m51cX{x}Y{idx}"
        cnt = (B6 + 1) - start
        ranges.append((start, cnt, mname, tname))
        cov_mods.append(mname)
        write_file(mname, f"""import Mask51Data

{HEADER}
theorem {tname} : (List.range' {start} {cnt}).all (fun y => (fastXY5 {L} {B7} {B8} {B9} {x} y).all (covered5 m51ev m51O)) = true := by decide
{FOOTER}""")
    small_ranges[x] = ranges

large_ranges = []
start = T
acc = 0
idx = 0
for x in range(T, B5 + 1):
    w = sum(count_xy(x, y) for y in range(1, B6 + 1) if (x ** 5) * (y ** 6) < L)
    if x > start and (acc + w > TARGET_TUPLES or x - start >= 128):
        mname = f"Mask51Cov{idx}"
        tname = f"m51c{idx}"
        cnt = x - start
        large_ranges.append((start, cnt, mname, tname))
        cov_mods.append(mname)
        write_file(mname, f"""import Mask51Data

{HEADER}
theorem {tname} : (List.range' {start} {cnt}).all (fun x => (fastAt5 {L} {B6} {B7} {B8} {B9} x).all (covered5 m51ev m51O)) = true := by decide
{FOOTER}""")
        start = x
        acc = 0
        idx += 1
    acc += w
if start <= B5:
    mname = f"Mask51Cov{idx}"
    tname = f"m51c{idx}"
    cnt = (B5 + 1) - start
    large_ranges.append((start, cnt, mname, tname))
    cov_mods.append(mname)
    write_file(mname, f"""import Mask51Data

{HEADER}
theorem {tname} : (List.range' {start} {cnt}).all (fun x => (fastAt5 {L} {B6} {B7} {B8} {B9} x).all (covered5 m51ev m51O)) = true := by decide
{FOOTER}""")

print(f"Generated {len(cov_mods)} coverage files")

# 10. Mask51.lean
all_imps = "".join(f"import {m}\n" for m in scan_mods + cov_mods)

sall_lines = []
for r in range(1, 14, 2):
    sall_lines.append(f"  by_cases h{r} : r = {r}\n  · subst r; exact m51s{r}")
sall_lines.append("  have h15 : r = 15 := by omega\n  subst r; exact m51s15")

dall_lines = []
for r in range(1, 30, 2):
    dall_lines.append(f"  by_cases h{r} : r = {r}\n  · subst r; exact m51d{r}")
dall_lines.append("  have h31 : r = 31 := by omega\n  subst r; exact m51d31")

def emit_range_dispatch(var, ranges):
    lines = []
    for i, (st, cnt, _, tname) in enumerate(ranges):
        if i + 1 < len(ranges):
            lines.append(f"  by_cases h{i} : {var} < {st + cnt}\n  · exact List.all_eq_true.mp {tname} {var} (List.mem_range'_1.mpr (by omega))")
        else:
            lines.append(f"  exact List.all_eq_true.mp {tname} {var} (List.mem_range'_1.mpr (by omega))")
    return "\n".join(lines)

covx_defs = ""
for x in range(T):
    covx_defs += f"""
theorem m51covX{x} : ∀ y, y ≤ {B6} → (fastXY5 {L} {B7} {B8} {B9} {x} y).all (covered5 m51ev m51O) = true := by
  intro y hy
{emit_range_dispatch("y", small_ranges[x])}
"""

small_dispatch = []
for x in range(T - 1):
    small_dispatch.append(f"  by_cases h{x} : x = {x}\n  · subst x; exact m51covX{x} y hy")
small_dispatch.append(f"  have hlast : x = {T - 1} := by omega\n  subst x; exact m51covX{T - 1} y hy")

mask51_code = f"""{all_imps}
{HEADER}
theorem m51sAll : ∀ r, r < 16 → r % 2 = 1 → sumRows m51ev (m51O r).values (m51O (32 - r)).values = true := by
  intro r hr ho
{chr(10).join(sall_lines)}

theorem m51dAll : ∀ r, r < 32 → r % 2 = 1 → diffRows m51ev (m51O r).values (m51O r).values = true := by
  intro r hr ho
{chr(10).join(dall_lines)}
{covx_defs}
theorem m51small : ∀ x, x < {T} → x ≤ {B5} → ∀ y, y ≤ {B6} → (fastXY5 {L} {B7} {B8} {B9} x y).all (covered5 m51ev m51O) = true := by
  intro x ht hx y hy
{chr(10).join(small_dispatch)}

theorem m51large : ∀ x, {T} ≤ x → x ≤ {B5} → (fastAt5 {L} {B6} {B7} {B8} {B9} x).all (covered5 m51ev m51O) = true := by
  intro x ht hx
{emit_range_dispatch("x", large_ranges)}

theorem m51complete : ∀ n, ProductRep5 n → n < {L} → covered5 m51ev m51O n = true :=
  fast5_cover_split (T := {T}) (B5 := {B5}) (B6 := {B6}) (B7 := {B7}) (B8 := {B8}) (B9 := {B9})
    (by decide) (by decide) (by decide) (by decide) (by decide) m51small m51large

theorem mask_bounded_product5_no_coprime_sum51 (a b c : Nat)
    (ha : ProductRep5 a) (hb : ProductRep5 b) (hc : ProductRep5 c)
    (hlt : c < {L}) (hg : a.gcd b = 1) : a + b ≠ c := by
  intro he
  exact residue5_no_coprime_sum m51ev m51O m51sAll m51dAll
    (m51complete a ha (by omega)) (m51complete b hb (by omega)) (m51complete c hc hlt)
    (productRep5_pos ha) (productRep5_pos hb) hg he
{FOOTER}"""
write_file("Mask51", mask51_code)

# Write topological wave manifest for parallel build
waves = [
    ["FiveFullCore"],
    ["Mask51EvenTree"] + [f"Mask51Odd{r}" for r in range(1, 32, 2)],
    ["Mask51EvenMask"],
    ["Mask51Data"],
    bucket_mods + chunk_mods + cov_mods,
    scan_mods,
    ["Mask51"],
    ["FiveFullClosure"],
]
with open(os.path.join(os.path.dirname(OUT), "waves.json"), "w") as f:
    json.dump(waves, f, indent=2)
print("Total modules:", sum(len(w) for w in waves), "Wave sizes:", [len(w) for w in waves])
