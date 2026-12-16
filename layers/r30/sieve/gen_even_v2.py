#!/usr/bin/env python3
"""Generate pure-kernel Lean 4 Even-c dyadic-band sieve modules using EvenV2Core + Mask50Core.

Usage:
  python3 gen_even_v2.py --tag Ev6 --v2 6 --lo-exp 50 --hi-exp 53 --M 400009
"""
import argparse, json, math, os, time

M2 = 65521
EVOK_STEP = 2500
COV_TARGET = 2500
COV_MAX_SPAN = 256
MAX_ROWS_CHUNK = 180
MAX_HITS_CHUNK = 2000

HDR = """set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
"""

def ceil_odd_fuel(limit, exp):
    """Smallest f such that (1 + 2*f)^exp >= limit."""
    x = int(round(limit ** (1.0 / exp)))
    while x > 0 and (x - 1) ** exp >= limit:
        x -= 1
    while x ** exp < limit:
        x += 1
    if x % 2 == 0:
        x += 1
    f = (x - 1) // 2
    assert (1 + 2 * f) ** exp >= limit
    assert f == 0 or (1 + 2 * (f - 1)) ** exp < limit
    return f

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

def fmt_mask(v, chunk_bits=16384):
    """Emit a large Nat mask as a balanced ||| tree of shifted hex chunks (avoids O(N^2) Lean hex parsing)."""
    if v == 0:
        return "0"
    if v.bit_length() <= chunk_bits:
        return f"0x{v:x}"
    chunks = []
    shift = 0
    mask = (1 << chunk_bits) - 1
    while v:
        c = v & mask
        if c:
            chunks.append(f"0x{c:x}" if shift == 0 else f"(0x{c:x} <<< {shift})")
        v >>= chunk_bits
        shift += chunk_bits
    def join(cs):
        if len(cs) == 1:
            return cs[0]
        mid = len(cs) // 2
        return f"({join(cs[:mid])} ||| {join(cs[mid:])})"
    return join(chunks)

def emit_balanced_tree(var, items, leaf_fn, indent="  "):
    """Emit balanced `if var < mid_key then ... else ...` dispatch."""
    if len(items) == 1:
        return leaf_fn(items[0])
    mid = len(items) // 2
    mk = items[mid][0]
    lo_s = emit_balanced_tree(var, items[:mid], leaf_fn, indent + "  ")
    hi_s = emit_balanced_tree(var, items[mid:], leaf_fn, indent + "  ")
    return f"if {var} < {mk} then\n{indent}{lo_s}\n{indent[:-2]}else\n{indent}{hi_s}"

def emit_balanced_tactic(var, items, leaf_fn, indent="  ", idx_box=None):
    """Emit balanced `by_cases` tactic tree over sorted keys (items = list of (key, payload))."""
    if idx_box is None:
        idx_box = [0]
    if len(items) == 1:
        return leaf_fn(items[0], indent)
    mid = len(items) // 2
    mk = items[mid][0]
    i = idx_box[0]; idx_box[0] += 1
    out = [f"{indent}by_cases h_{i} : {var} < {mk}"]
    out.append(f"{indent}· " + emit_balanced_tactic(var, items[:mid], leaf_fn, indent + "  ", idx_box).lstrip())
    out.append(f"{indent}· " + emit_balanced_tactic(var, items[mid:], leaf_fn, indent + "  ", idx_box).lstrip())
    return "\n".join(out)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--v2", type=int, required=True)
    ap.add_argument("--lo-exp", type=int, required=True)
    ap.add_argument("--hi-exp", type=int, required=True)
    ap.add_argument("--M", type=int, required=True)
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--max-rows", type=int, default=MAX_ROWS_CHUNK)
    ap.add_argument("--max-hits", type=int, default=MAX_HITS_CHUNK)
    ap.add_argument("--o-group", type=int, default=16)
    ap.add_argument("--b-group", type=int, default=8)
    ap.add_argument("--batch-pairs", type=int, default=8)
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()

    TAG = args.tag
    tag = TAG.lower()
    v2 = args.v2
    shift = 1 << v2
    MOD = 6 * shift
    LO = 1 << args.lo_exp
    HI = 1 << args.hi_exp
    assert LO % shift == 0 and HI % shift == 0 and LO < HI
    mLo = LO // shift
    mHi = HI // shift
    M = args.M
    MAX_R = args.max_rows
    MAX_H = args.max_hits

    t0 = time.time()
    B4f = ceil_odd_fuel(HI, 4)
    B5f = ceil_odd_fuel(HI, 5)
    B6f = ceil_odd_fuel(HI, 6)
    B7f = ceil_odd_fuel(HI, 7)
    B4_lim = 1 + 2 * B4f

    # Odd primes up to B4_lim
    sieve = bytearray(b"\x01") * (B4_lim + 2)
    sieve[0] = sieve[1] = 0
    for i in range(2, int((B4_lim + 1) ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : B4_lim + 2 : i] = b"\x00" * ((B4_lim + 1 - i * i) // i + 1)
    odd_primes = [i for i in range(3, B4_lim + 2, 2) if sieve[i]]

    odds = []
    def gen(idx, cur):
        odds.append(cur)
        for j in range(idx, len(odd_primes)):
            p = odd_primes[j]
            p4 = p ** 4
            if cur * p4 >= HI:
                break
            v = cur * p4
            while v < HI:
                gen(j + 1, v)
                v *= p
    gen(0, 1)
    odds.sort()
    c_ms = [m for m in odds if mLo <= m < mHi]
    c_vals = [shift * m for m in c_ms]
    c_set = set(c_vals)
    cs = [[c for c in c_vals if c % 3 == r3] for r3 in range(3)]
    odd_keys = list(range(1, MOD, 2))
    bk = {k: [] for k in odd_keys}
    for x in odds:
        bk[x % MOD].append(x)

    # Buckets mod M + collision extras
    em_vals = []
    em2_vals = []
    for r3 in range(3):
        em = 0; em2 = 0
        for x in cs[r3]:
            em |= 1 << (x % M)
            em2 |= 1 << (x % M2)
        em_vals.append(em); em2_vals.append(em2)

    bm_vals = {}; kt_pairs = {}; extras = {}
    tot_extras = 0
    for k in odd_keys:
        bm = 0; seen = set(); ktp = []; ex = []
        for x in bk[k]:
            r = x % M
            if r in seen:
                ex.append(x)
            else:
                seen.add(r)
                bm |= 1 << r
                ktp.append((r, x))
        ktp.sort()
        bm_vals[k] = bm; kt_pairs[k] = ktp; extras[k] = ex
        tot_extras += len(ex)

    # Build valid pairs (ka < kb) and compute exact hits & check 0 true coprime hits
    maskM = (1 << M) - 1
    def get_hits(em, bm, sh):
        rot = ((em >> sh) | ((em << (M - sh)) & maskM)) if sh else em
        inter = bm & rot
        js = []
        while inter:
            lsb = inter & -inter
            js.append(lsb.bit_length() - 1)
            inter ^= lsb
        return js

    pairs_raw = []
    tot_rows = 0; tot_hits = 0; max_row_hits = 0
    for ka in odd_keys:
        for kb in odd_keys:
            if ka >= kb:
                continue
            if (ka + kb) % (2 * shift) != shift:
                continue
            if ka % 3 == 0 and kb % 3 == 0:
                continue
            r3 = (ka + kb) % 3
            if len(bk[ka]) <= len(bk[kb]):
                r_row, r_col = ka, kb
            else:
                r_row, r_col = kb, ka
            em = em_vals[r3]; bm = bm_vals[r_col]
            kmap = dict(kt_pairs[r_col])
            # Check extras for true coprime hits
            for b_ex in extras[r_col]:
                for a in bk[r_row]:
                    s = a + b_ex
                    if s in c_set and math.gcd(a, b_ex) == 1:
                        raise RuntimeError(f"TRUE HIT (extra): {a} + {b_ex} = {s}")
            rows = []
            phits = 0
            for a in bk[r_row]:
                js = get_hits(em, bm, a % M)
                for j in js:
                    b = kmap[j]
                    s = a + b
                    if s in c_set and math.gcd(a, b) == 1:
                        raise RuntimeError(f"TRUE HIT: {a} + {b} = {s}")
                rows.append((a, js))
                phits += len(js)
                if len(js) > max_row_hits:
                    max_row_hits = len(js)
            tot_rows += len(rows); tot_hits += phits
            pairs_raw.append((ka, kb, r_row, r_col, r3, rows, phits))

    print(f"[{TAG}] v2={v2} [2^{args.lo_exp}, 2^{args.hi_exp}) MOD={MOD} M={M}")
    print(f"  fuels: B4f={B4f} B5f={B5f} B6f={B6f} B7f={B7f}")
    print(f"  #odds={len(odds)}, #c={len(c_vals)} ({[len(cs[i]) for i in range(3)]}), max_bk={max(len(v) for v in bk.values())}")
    print(f"  extras={tot_extras}, pairs={len(pairs_raw)}, rows={tot_rows}, hits={tot_hits}, max_row_hits={max_row_hits}, true_hits=0 ({time.time()-t0:.2f}s)")
    if args.dry_run:
        return

    SRC = os.path.join(args.out_dir, "src")
    os.makedirs(SRC, exist_ok=True)
    for fn in os.listdir(SRC):
        if fn.startswith(TAG) and fn.endswith(".lean"):
            os.remove(os.path.join(SRC, fn))

    waves = []
    # Wave 0: CTree0..2 + OTrees groups
    w0 = []
    for r3 in range(3):
        mod = f"{TAG}CTree{r3}"
        w0.append(mod)
        with open(f"{SRC}/{mod}.lean", "w") as f:
            f.write(f"import EvenV2Core\nnamespace JSP000780.Finite\n{HDR}\n")
            f.write(f"def {tag}C{r3} : SearchTree := {build_st(cs[r3])}\n")
            f.write("end JSP000780.Finite\n")

    o_groups = [odd_keys[i : i + args.o_group] for i in range(0, len(odd_keys), args.o_group)]
    key_to_og = {}
    for gi, grp in enumerate(o_groups):
        for k in grp:
            key_to_og[k] = gi
        mod = f"{TAG}OT{gi}"
        w0.append(mod)
        with open(f"{SRC}/{mod}.lean", "w") as f:
            f.write(f"import EvenV2Core\nnamespace JSP000780.Finite\n{HDR}\n")
            for k in grp:
                f.write(f"def {tag}O{k} : SearchTree := {build_st(bk[k])}\n")
            f.write("end JSP000780.Finite\n")
    waves.append(w0)

    # Wave 1: Trees (balanced dispatch) + Ev0..2 + Bucket groups (bm, K, ex, bucketMainOK)
    w1 = [f"{TAG}Trees"]
    with open(f"{SRC}/{TAG}Trees.lean", "w") as f:
        for r3 in range(3):
            f.write(f"import {TAG}CTree{r3}\n")
        for gi in range(len(o_groups)):
            f.write(f"import {TAG}OT{gi}\n")
        f.write(f"namespace JSP000780.Finite\n{HDR}\n")
        f.write(f"def {tag}C : Nat → SearchTree\n  | 0 => {tag}C0\n  | 1 => {tag}C1\n  | 2 => {tag}C2\n  | _ => SearchTree.empty\n\n")
        o_items = [(k, f"{tag}O{k}") for k in odd_keys]
        f.write(f"def {tag}O (k : Nat) : SearchTree :=\n  " +
                emit_balanced_tree("k", o_items, lambda it: it[1], "    ") + "\n")
        f.write("end JSP000780.Finite\n")

    for r3 in range(3):
        mod = f"{TAG}Ev{r3}"
        w1.append(mod)
        with open(f"{SRC}/{mod}.lean", "w") as f:
            f.write(f"import {TAG}CTree{r3}\nnamespace JSP000780.Finite\n{HDR}\n")
            f.write(f"def {tag}cm{r3} : Nat := {fmt_mask(em_vals[r3])}\n")
            f.write(f"def {tag}cm2_{r3} : Nat := {fmt_mask(em2_vals[r3])}\n")
            f.write(f"def {tag}cfast{r3} (n : Nat) : Bool := evenFast {M2} {tag}cm2_{r3} {tag}C{r3} n\n")
            f.write(f"def {tag}cv{r3} (n : Nat) : Bool := maskedEven {M} {tag}cm{r3} {tag}cfast{r3} n\n")
            f.write("end JSP000780.Finite\n")

    b_groups = [odd_keys[i : i + args.b_group] for i in range(0, len(odd_keys), args.b_group)]
    key_to_bg = {}
    for gi, grp in enumerate(b_groups):
        for k in grp:
            key_to_bg[k] = gi
        mod = f"{TAG}B{gi}"
        w1.append(mod)
        needed_og = sorted({key_to_og[k] for k in grp})
        with open(f"{SRC}/{mod}.lean", "w") as f:
            for og in needed_og:
                f.write(f"import {TAG}OT{og}\n")
            f.write(f"namespace JSP000780.Finite\n{HDR}\n")
            for k in grp:
                ex_s = "[" + ",".join(map(str, extras[k])) + "]"
                f.write(f"def {tag}bm{k} : Nat := {fmt_mask(bm_vals[k])}\n")
                f.write(f"def {tag}K{k} : KeyTree := {build_kt(kt_pairs[k])}\n")
                f.write(f"def {tag}ex{k} : List Nat := {ex_s}\n")
                f.write(f"theorem {tag}bucket{k} : bucketMainOK {M} {tag}bm{k} {tag}K{k} {tag}ex{k} {tag}O{k}.values = true := by decide\n")
            f.write("end JSP000780.Finite\n")
    waves.append(w1)

    # Wave 2: EvOK slices + Odd-only coverage chunks
    w2 = []
    evok_chunks = {0: [], 1: [], 2: []}
    for r3 in range(3):
        n_ev = len(cs[r3])
        if n_ev == 0:
            continue
        n_ch = (n_ev + EVOK_STEP - 1) // EVOK_STEP
        for i in range(n_ch):
            mod = f"{TAG}EvOK{r3}_{i}"
            w2.append(mod)
            evok_chunks[r3].append(mod)
            with open(f"{SRC}/{mod}.lean", "w") as f:
                f.write(f"import {TAG}Ev{r3}\nnamespace JSP000780.Finite\n{HDR}\n")
                f.write(f"theorem {tag}evok{r3}_{i} : evenMaskOK {M} {M2} {tag}cm{r3} {tag}cm2_{r3} (({tag}C{r3}.values.drop {i * EVOK_STEP}).take {EVOK_STEP}) = true := by decide\n")
                f.write("end JSP000780.Finite\n")

    def count_odd_xy(x, y):
        p2 = (x ** 4) * (y ** 5)
        if p2 >= HI:
            return 0
        cnt = 0
        for jz in range(B6f):
            z = 1 + 2 * jz
            p3 = p2 * (z ** 6)
            if p3 >= HI:
                break
            for jw in range(B7f):
                w = 1 + 2 * jw
                if p3 * (w ** 7) >= HI:
                    break
                cnt += 1
        return cnt

    def count_odd_x(x):
        p1 = x ** 4
        if p1 >= HI:
            return 0
        cnt = 0
        for jy in range(B5f):
            y = 1 + 2 * jy
            if p1 * (y ** 5) >= HI:
                break
            cnt += count_odd_xy(x, y)
        return cnt

    cov_mods = []
    cov_entries = []  # (start_x, end_x_excl, kind, info)
    cur_st = None; cur_fuel = 0; cur_cnt = 0; tot_tuples = 0
    chk_expr = f"(oddCovered {MOD} {shift} {mLo} {mHi} {tag}O {tag}C)"

    def flush_x_chunk():
        nonlocal cur_st, cur_fuel, cur_cnt
        if cur_st is None:
            return
        idx = len(cov_mods)
        mod = f"{TAG}Cov{idx}"
        cov_mods.append(mod)
        thm = f"{tag}cov{idx}"
        with open(f"{SRC}/{mod}.lean", "w") as f:
            f.write(f"import {TAG}Trees\nnamespace JSP000780.Finite\n{HDR}\n")
            f.write(f"theorem {thm} : allOddPow {HI} 1 4 (allOddYZW {HI} {B5f} {B6f} {B7f} {chk_expr}) {cur_fuel} {cur_st} = true := by decide\n")
            f.write("end JSP000780.Finite\n")
        cov_entries.append((cur_st, cur_st + 2 * cur_fuel, "xchunk", (thm, cur_st, cur_fuel)))
        cur_st = None; cur_fuel = 0; cur_cnt = 0

    for jx in range(B4f):
        x = 1 + 2 * jx
        cx = count_odd_x(x)
        tot_tuples += cx
        if cx > COV_TARGET:
            flush_x_chunk()
            # Split y for this x
            y_chunks = []
            yst = 1; yfuel = 0; ycnt = 0
            for jy in range(B5f):
                y = 1 + 2 * jy
                cy = count_odd_xy(x, y)
                if yfuel > 0 and (ycnt + cy > COV_TARGET or yfuel >= COV_MAX_SPAN):
                    y_chunks.append((yst, yfuel))
                    yst = y; yfuel = 1; ycnt = cy
                else:
                    yfuel += 1; ycnt += cy
            if yfuel > 0:
                y_chunks.append((yst, yfuel))
            y_thms = []
            for yi, (ys, yf) in enumerate(y_chunks):
                mod = f"{TAG}CovX{x}Y{yi}"
                cov_mods.append(mod)
                thm = f"{tag}covX{x}Y{yi}"
                with open(f"{SRC}/{mod}.lean", "w") as f:
                    f.write(f"import {TAG}Trees\nnamespace JSP000780.Finite\n{HDR}\n")
                    f.write(f"theorem {thm} : allOddPow {HI} ({x} ^ 4) 5 (allOddZW {HI} {B6f} {B7f} {chk_expr}) {yf} {ys} = true := by decide\n")
                    f.write("end JSP000780.Finite\n")
                y_thms.append((ys, (thm, ys, yf)))
            cov_entries.append((x, x + 2, "ysplit", (x, y_thms)))
        else:
            if cur_st is not None and (cur_cnt + cx > COV_TARGET or cur_fuel >= COV_MAX_SPAN):
                flush_x_chunk()
            if cur_st is None:
                cur_st = x; cur_fuel = 1; cur_cnt = cx
            else:
                cur_fuel += 1; cur_cnt += cx
    flush_x_chunk()
    w2.extend(cov_mods)
    waves.append(w2)

    # Wave 3: Sum-pair chunks (batch small single-chunk pairs; split large pairs)
    small_pairs = []
    large_pairs = []
    for item in pairs_raw:
        ka, kb, r_row, r_col, r3, rows, phits = item
        if len(rows) <= MAX_R and phits <= MAX_H:
            small_pairs.append(item)
        else:
            large_pairs.append(item)

    # Sort small pairs by (r3, key_to_bg[r_col], key_to_og[r_row]) to minimize imports per batch
    small_pairs.sort(key=lambda it: (it[4], key_to_bg[it[3]], key_to_og[it[2]], it[0], it[1]))
    w3 = []
    pair_to_mod_thm = {}  # (ka, kb) -> (mod, thm_for_ka_kb)

    cur_batch = []; cur_r = 0; cur_h = 0; batch_idx = 0
    def flush_small_batch():
        nonlocal cur_batch, cur_r, cur_h, batch_idx
        if not cur_batch:
            return
        mod = f"{TAG}SB{batch_idx}"
        batch_idx += 1
        w3.append(mod)
        imps = set()
        for ka, kb, r_row, r_col, r3, rows, phits in cur_batch:
            imps.add(f"{TAG}Ev{r3}")
            imps.add(f"{TAG}B{key_to_bg[r_col]}")
            imps.add(f"{TAG}OT{key_to_og[r_row]}")
        with open(f"{SRC}/{mod}.lean", "w") as f:
            for im in sorted(imps):
                f.write(f"import {im}\n")
            f.write(f"namespace JSP000780.Finite\n{HDR}\n")
            for ka, kb, r_row, r_col, r3, rows, phits in cur_batch:
                items_s = ",".join(f"({a},[{','.join(map(str, js))}])" for a, js in rows)
                rname = f"{tag}r_{r_row}_{r_col}"
                ex_proof = "rfl" if not extras[r_col] else "(by decide)"
                thm = f"{tag}p_{ka}_{kb}"
                f.write(f"private def {rname} : List (Nat × List Nat) := [{items_s}]\n")
                if r_row == ka:
                    f.write(f"theorem {thm} : sumPairsOK {tag}cv{r3} {tag}O{ka}.values {tag}O{kb}.values :=\n")
                    f.write(f"  sumPairsOK_of_single (by decide) {tag}bucket{r_col} {ex_proof} {rname} (by decide) (by decide)\n")
                else:
                    f.write(f"theorem {thm} : sumPairsOK {tag}cv{r3} {tag}O{ka}.values {tag}O{kb}.values :=\n")
                    f.write(f"  sumPairsOK_comm (sumPairsOK_of_single (by decide) {tag}bucket{r_col} {ex_proof} {rname} (by decide) (by decide))\n")
                pair_to_mod_thm[(ka, kb)] = (mod, thm)
            f.write("end JSP000780.Finite\n")
        cur_batch = []; cur_r = 0; cur_h = 0

    for it in small_pairs:
        _, _, _, _, _, rows, phits = it
        if cur_batch and (len(cur_batch) >= args.batch_pairs or cur_r + len(rows) > MAX_R * 2 or cur_h + phits > MAX_H):
            flush_small_batch()
        cur_batch.append(it)
        cur_r += len(rows); cur_h += phits
    flush_small_batch()

    # Large pairs: split into chunks in w3, assemble in w4
    large_asm = []
    for ka, kb, r_row, r_col, r3, rows, phits in large_pairs:
        cmods = []
        c = []; ch = 0
        def flush_lc():
            nonlocal c, ch
            ci = len(cmods)
            mod = f"{TAG}C{ka}_{kb}_{ci}"
            cmods.append(mod); w3.append(mod)
            rname = f"{tag}cr_{ka}_{kb}_{ci}"
            hname = f"{tag}ch_{ka}_{kb}_{ci}"
            items_s = ",".join(f"({a},[{','.join(map(str, js))}])" for a, js in c)
            with open(f"{SRC}/{mod}.lean", "w") as f:
                f.write(f"import {TAG}Ev{r3}\nimport {TAG}B{key_to_bg[r_col]}\nnamespace JSP000780.Finite\n{HDR}\n")
                f.write(f"def {rname} : List (Nat × List Nat) := [{items_s}]\n")
                f.write(f"theorem {hname} : allSumCerts {M} {tag}cm{r3} {tag}bm{r_col} {tag}cfast{r3} {tag}K{r_col} {rname} = true := by decide\n")
                f.write("end JSP000780.Finite\n")
            c = []; ch = 0
        for a, js in rows:
            if c and (len(c) >= MAX_R or ch + len(js) > MAX_H):
                flush_lc()
            c.append((a, js)); ch += len(js)
        if c:
            flush_lc()
        large_asm.append((ka, kb, r_row, r_col, r3, cmods))
    waves.append(w3)

    # Wave 4: EvOK + Cov + large pair assemblers
    w4 = [f"{TAG}EvOK", f"{TAG}Cov"]
    with open(f"{SRC}/{TAG}EvOK.lean", "w") as f:
        for r3 in range(3):
            f.write(f"import {TAG}Ev{r3}\n")
            for m in evok_chunks[r3]:
                f.write(f"import {m}\n")
        f.write(f"import {TAG}Trees\nnamespace JSP000780.Finite\n{HDR}\n")
        for r3 in range(3):
            n_ch = len(evok_chunks[r3])
            if n_ch == 0:
                f.write(f"theorem {tag}evok{r3} : evenMaskOK {M} {M2} {tag}cm{r3} {tag}cm2_{r3} {tag}C{r3}.values = true := rfl\n")
            elif n_ch == 1:
                f.write(f"theorem {tag}evok{r3} : evenMaskOK {M} {M2} {tag}cm{r3} {tag}cm2_{r3} {tag}C{r3}.values = true := by\n")
                f.write(f"  refine evenMaskOK_of_chunks {EVOK_STEP} (by decide) 1 (by decide) fun i hi => ?_\n")
                f.write(f"  have : i = 0 := by omega\n  subst this; exact {tag}evok{r3}_0\n")
            else:
                f.write(f"theorem {tag}evok{r3} : evenMaskOK {M} {M2} {tag}cm{r3} {tag}cm2_{r3} {tag}C{r3}.values = true := by\n")
                f.write(f"  refine evenMaskOK_of_chunks {EVOK_STEP} (by decide) {n_ch} (by decide) fun i hi => ?_\n")
                for i in range(n_ch - 1):
                    f.write(f"  by_cases h{i} : i = {i}\n  · subst h{i}; exact {tag}evok{r3}_{i}\n")
                f.write(f"  have hlast : i = {n_ch - 1} := by omega\n  subst hlast; exact {tag}evok{r3}_{n_ch - 1}\n")
        f.write(f"\ndef {tag}Cm : Nat → Nat → Bool\n  | 0 => {tag}cv0\n  | 1 => {tag}cv1\n  | 2 => {tag}cv2\n  | _ => fun _ => false\n\n")
        f.write(f"theorem {tag}hCm : ∀ r3 n, r3 < 3 → ({tag}C r3).has n = true → {tag}Cm r3 n = true := by\n")
        f.write("  intro r3 n hr h\n  match r3 with\n")
        for r3 in range(3):
            f.write(f"  | {r3} => exact even_mem_to_masked {tag}evok{r3} h\n")
        f.write("  | _ + 3 => omega\nend JSP000780.Finite\n")

    with open(f"{SRC}/{TAG}Cov.lean", "w") as f:
        for m in cov_mods:
            f.write(f"import {m}\n")
        f.write(f"namespace JSP000780.Finite\n{HDR}\n")
        for st, en, kind, info in cov_entries:
            if kind == "ysplit":
                x, y_thms = info
                f.write(f"private theorem {tag}cov_x{x} : allOddPow {HI} ({x} ^ 4) 5 (allOddZW {HI} {B6f} {B7f} {chk_expr}) {B5f} 1 = true := by\n")
                f.write("  refine allOddPow_split fun y hy1 hyo hylt hlt => ?_\n")
                def yleaf(it, ind):
                    _, (thm, ys, yf) = it
                    return f"{ind}exact allOddPow_sound {thm} (by omega) (by omega) (by omega) hlt"
                f.write(emit_balanced_tactic("y", y_thms, yleaf, "  ") + "\n\n")
        f.write(f"theorem {tag}complete : ∀ n, ProductRep n → n % 2 = 1 → n < {HI} → {chk_expr} n = true := by\n")
        f.write(f"  refine allOdd_cover_range (B4f := {B4f}) (B5f := {B5f}) (B6f := {B6f}) (B7f := {B7f}) (by decide) (by decide) (by decide) (by decide) ?_\n")
        f.write("  intro x hx1 hxo hxlt\n")
        cov_items = [(st, (kind, info)) for st, en, kind, info in cov_entries]
        def xleaf(it, ind):
            st, (kind, info) = it
            if kind == "xchunk":
                thm, cs_, cf_ = info
                return f"{ind}exact odd_x_of_chunk {thm} (by omega) (by omega) (by omega)"
            else:
                x, _ = info
                return f"{ind}have hx_eq : x = {x} := by omega\n{ind}subst hx_eq; exact {tag}cov_x{x}"
        f.write(emit_balanced_tactic("x", cov_items, xleaf, "  ") + "\n")
        f.write("end JSP000780.Finite\n")

    for ka, kb, r_row, r_col, r3, cmods in large_asm:
        pmod = f"{TAG}P{ka}_{kb}"
        w4.append(pmod)
        thm = f"{tag}p_{ka}_{kb}"
        ex_proof = "rfl" if not extras[r_col] else "(by decide)"
        rlist = ", ".join(f"{tag}cr_{ka}_{kb}_{i}" for i in range(len(cmods)))
        with open(f"{SRC}/{pmod}.lean", "w") as f:
            f.write(f"import {TAG}OT{key_to_og[r_row]}\n")
            for cm in cmods:
                f.write(f"import {cm}\n")
            f.write(f"namespace JSP000780.Finite\n{HDR}\n")
            f.write(f"private theorem {thm}_raw : sumPairsOK {tag}cv{r3} {tag}O{r_row}.values {tag}O{r_col}.values := by\n")
            f.write(f"  refine sumPairsOK_of_chunks (by decide) {tag}bucket{r_col} {ex_proof} [{rlist}] (by decide) ?_\n")
            f.write("  intro ch hch\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch\n")
            f.write("  rcases hch with " + " | ".join("rfl" for _ in cmods) + "\n")
            for i in range(len(cmods)):
                f.write(f"  · exact {tag}ch_{ka}_{kb}_{i}\n")
            if r_row == ka:
                f.write(f"theorem {thm} : sumPairsOK {tag}cv{r3} {tag}O{ka}.values {tag}O{kb}.values := {thm}_raw\n")
            else:
                f.write(f"theorem {thm} : sumPairsOK {tag}cv{r3} {tag}O{ka}.values {tag}O{kb}.values := sumPairsOK_comm {thm}_raw\n")
            f.write("end JSP000780.Finite\n")
        pair_to_mod_thm[(ka, kb)] = (pmod, thm)
    waves.append(w4)

    # Wave 5: Final {TAG}.lean (balanced binary dispatch on ka, then tiny kb)
    all_pair_mods = sorted({m for m, _ in pair_to_mod_thm.values()})
    by_ka = {}
    for (ka, kb), (_, thm) in sorted(pair_to_mod_thm.items()):
        by_ka.setdefault(ka, []).append((kb, thm))
    ka_items = sorted(by_ka.items())
    with open(f"{SRC}/{TAG}.lean", "w") as f:
        f.write(f"import {TAG}EvOK\nimport {TAG}Cov\n")
        for pm in all_pair_mods:
            f.write(f"import {pm}\n")
        f.write(f"namespace JSP000780.Finite\n{HDR}\n")
        f.write(f"private theorem {tag}hPairs : ∀ ka kb, ka < {MOD} → kb < {MOD} → ka % 2 = 1 → kb % 2 = 1 →\n")
        f.write(f"    (ka + kb) % {2 * shift} = {shift} → ¬ (ka % 3 = 0 ∧ kb % 3 = 0) → ka < kb →\n")
        f.write(f"    sumPairsOK ({tag}Cm ((ka + kb) % 3)) ({tag}O ka).values ({tag}O kb).values := by\n")
        f.write("  intro ka kb hka hkb hoa hob hsm hn3 hlt\n")
        def kaleaf(it, ind):
            ka, kbs = it
            lines = [f"{ind}have hka_eq : ka = {ka} := by omega", f"{ind}subst hka_eq"]
            if len(kbs) == 1:
                kb, thm = kbs[0]
                lines.append(f"{ind}have hkb_eq : kb = {kb} := by omega")
                lines.append(f"{ind}subst hkb_eq; exact {thm}")
            else:
                def kbleaf(kit, kind_):
                    kb, thm = kit
                    return f"{kind_}have hkb_eq : kb = {kb} := by omega\n{kind_}subst hkb_eq; exact {thm}"
                lines.append(emit_balanced_tactic("kb", kbs, kbleaf, ind))
            return "\n".join(lines)
        f.write(emit_balanced_tactic("ka", ka_items, kaleaf, "  ") + "\n\n")
        f.write(f"theorem {tag}_no_coprime_sum (a b c : Nat)\n")
        f.write("    (ha : ProductRep a) (hb : ProductRep b)\n")
        f.write(f"    (hm : ProductRep (c / {shift}))\n")
        f.write(f"    (hlo : {LO} ≤ c) (hhi : c < {HI})\n")
        f.write(f"    (hdiv : c % {shift} = 0) (hndiv : c % {2 * shift} ≠ 0)\n")
        f.write("    (hg : a.gcd b = 1) : a + b ≠ c := by\n")
        f.write("  intro he\n")
        f.write(f"  exact even_v2_no_sum_of_div (shift := {shift}) (by decide) (by decide) hdiv hndiv hg he\n")
        f.write("    fun m hm_eq hao hbo hmo =>\n")
        f.write(f"      even_v2_no_coprime_sum (shift := {shift}) (MOD := {MOD}) (mLo := {mLo}) (mHi := {mHi}) (HI := {HI})\n")
        f.write(f"        (by decide) (by decide) (by decide) {tag}O {tag}C {tag}Cm {tag}hCm {tag}complete {tag}hPairs\n")
        f.write("        ha hb (hm_eq ▸ hm) hao hbo hmo (by omega) (by omega) (by omega) (by omega) hg\n")
        f.write("end JSP000780.Finite\n")
    waves.append([TAG])

    wpath = os.path.join(args.out_dir, f"waves_{TAG}.json")
    with open(wpath, "w") as f:
        json.dump(waves, f, indent=2)
    print(f"  tuples={tot_tuples}, cov_mods={len(cov_mods)}, small_batches={batch_idx}, large_pairs={len(large_pairs)}")
    print(f"  waves={[len(w) for w in waves]} (total {sum(len(w) for w in waves)} mods) written in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()
