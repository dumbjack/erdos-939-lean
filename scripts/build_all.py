#!/usr/bin/env python3
"""Portable topological builder for JSP-000780 (Erdos #939) / R31Closure.

Compiles the 3,227 local Lean 4 modules across layers/r6..r31 into a single
output tree (default: build/obj) with exact per-layer flags:
  - r6:      lean --root=<src> -o <olean> <lean>
  - r21..31: lean -DrelaxedAutoImplicit=false -R <src> -o <olean> <lean>

Modules whose transitive closure does not reference Mathlib or OAI are built
with a minimal LEAN_PATH (local/extra obj dirs only) to keep memory usage and
startup latency low.
"""
import argparse
import concurrent.futures
import glob
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import threading
import time
from collections import defaultdict, deque

EXPECTED_LEAN_COMMIT = "5045d0056413266e57c625dcd7c365b10e377c52"

LAYER_IDS = [
    "r6",
    "r21",
    "r23",
    "r24",
    "r27",
    "r28_mask50",
    "r29",
    "r30/sieve",
    "r30/analytic",
    "r30/closure",
    "r31/sieve",
    "r31/analytic",
    "r31/closure",
]

# Modules known to use elevated RAM on 16 GiB hosts (e.g. r31 W3b_masked, ASh,
# AOk, BSplit, Case2, CovNsL, BmB/BmC, and r30 Ev4/Ev5/Ev6 masked waves).
HEAVY_PREFIXES = (
    "Mp_", "ASh_", "AOk_", "BSplit_", "CovNsL_", "BmB_", "BmC_",
    "Ev4_", "Ev5_", "Ev6_", "Case2", "CovNs_", "Buck_",
)


def parse_imports(fp: pathlib.Path):
    """Extract imported module names from a Lean 4 file header."""
    res = []
    in_block = 0
    with open(fp, "r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if in_block > 0:
                in_block += line.count("/-") - line.count("-/")
                continue
            if not s or s.startswith("--"):
                continue
            if s.startswith("/-"):
                in_block += line.count("/-") - line.count("-/")
                continue
            if s.startswith("prelude") or s.startswith("module"):
                continue
            if re.match(r"^(?:public\s+|meta\s+)?import\s+", s):
                rest = re.sub(r"^(?:public\s+|meta\s+)?import\s+(?:all\s+)?", "", s)
                rest = rest.split("--", 1)[0].strip()
                for tok in rest.split():
                    res.append(tok)
                continue
            break
    return res


def index_modules(repo_root: pathlib.Path):
    mods = {}
    for lid in LAYER_IDS:
        sroot = repo_root / "layers" / lid / "src"
        if not sroot.is_dir():
            continue
        for fp in sorted(sroot.rglob("*.lean")):
            rel = fp.relative_to(sroot)
            mod = ".".join(rel.with_suffix("").parts)
            if mod in mods:
                raise RuntimeError(f"Duplicate module {mod}: {mods[mod]['layer']} vs {lid}")
            mods[mod] = {
                "name": mod,
                "layer": lid,
                "src_root": sroot,
                "src": fp,
                "rel": rel,
                "size": fp.stat().st_size,
            }
    return mods


def compute_closure(mods, target: str):
    if target not in mods:
        raise RuntimeError(f"Target module not found: {target}")
    visited = set()
    ext = set()
    deps = {}
    q = deque([target])
    while q:
        m = q.popleft()
        if m in visited:
            continue
        visited.add(m)
        imps = parse_imports(mods[m]["src"])
        local_deps = []
        for im in imps:
            if im in mods:
                local_deps.append(im)
                if im not in visited:
                    q.append(im)
            else:
                ext.add(im)
        deps[m] = (local_deps, [im for im in imps if im not in mods])
    return visited, deps, ext


def topo_sort(visited, deps):
    indeg = {m: 0 for m in visited}
    rev = defaultdict(list)
    for m in visited:
        for d in deps[m][0]:
            indeg[m] += 1
            rev[d].append(m)
    ready = sorted(m for m, k in indeg.items() if k == 0)
    q = deque(ready)
    order = []
    depth = {m: 0 for m in visited}
    while q:
        m = q.popleft()
        order.append(m)
        for nxt in rev[m]:
            if depth[m] + 1 > depth[nxt]:
                depth[nxt] = depth[m] + 1
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                q.append(nxt)
    if len(order) != len(visited):
        raise RuntimeError(f"Import cycle detected: sorted {len(order)} / {len(visited)}")
    return order, depth


def is_heavy_module(mod: str, size: int, heavy_set: set, needs_full_env: bool) -> bool:
    if mod in heavy_set:
        return True
    if needs_full_env:
        return True
    if size >= 400_000:
        return True
    return mod.startswith(HEAVY_PREFIXES)


def load_heavy_set(repo_root: pathlib.Path):
    heavy = set()
    w31 = repo_root / "layers/r31/sieve/waves.json"
    if w31.is_file():
        data = json.loads(w31.read_text(encoding="utf-8"))
        for w in data:
            if w.get("tier") == "heavy":
                heavy.update(w.get("modules", []))
    return heavy


def resolve_oai_lib_dir(oai_dir: pathlib.Path) -> pathlib.Path:
    cand = oai_dir / ".lake" / "build" / "lib" / "lean"
    if cand.is_dir():
        return cand
    if (oai_dir / "OAI").is_dir():
        return oai_dir
    raise RuntimeError(f"Cannot locate compiled OAI lean dir under {oai_dir}")


def resolve_mathlib_lib_dirs(mathlib_pkgs: pathlib.Path):
    dirs = sorted(pathlib.Path(p) for p in glob.glob(str(mathlib_pkgs / "*" / ".lake" / "build" / "lib" / "lean")))
    if not dirs:
        raise RuntimeError(f"No compiled package dirs found under {mathlib_pkgs}/*/.lake/build/lib/lean")
    return dirs


def main():
    ap = argparse.ArgumentParser(description="Build JSP-000780 (Erdos #939) Lean 4 modules in topological order.")
    ap.add_argument("--repo-root", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent.parent)
    ap.add_argument("--target", default="R31Closure", help="Root module to build (default: R31Closure)")
    ap.add_argument("--oai-dir", type=pathlib.Path, default=None, help="Path to built OAI project root or lib/lean dir")
    ap.add_argument("--mathlib-pkgs", type=pathlib.Path, default=None, help="Path to mathlib .lake/packages dir")
    ap.add_argument("--out-dir", type=pathlib.Path, default=None, help="Output dir (default: <repo-root>/build)")
    ap.add_argument("--extra-olean-path", action="append", default=[], help="Read-only prebuilt .olean search dir (repeatable)")
    ap.add_argument("--jobs", type=int, default=2, help="Parallel workers for light pure-kernel modules (default: 2)")
    ap.add_argument("--jobs-heavy", type=int, default=1, help="Parallel workers for heavy / Mathlib+OAI modules (default: 1)")
    ap.add_argument("--resume", action="store_true", help="Skip modules with existing fresh .olean in out-dir")
    ap.add_argument("--only-mods", default="", help="Comma-separated subset of modules to build (for targeted checks)")
    ap.add_argument("--lean-bin", default=shutil.which("lean") or "lean", help="Path to lean executable")
    ap.add_argument("--skip-version-check", action="store_true", help="Skip Lean 4.34.1 commit check")
    ap.add_argument("--dry-run", action="store_true", help="Inspect closure & build plan without compiling")
    args = ap.parse_args()

    repo_root = args.repo_root.resolve()
    out_dir = (args.out_dir or (repo_root / "build")).resolve()
    obj_dir = out_dir / "obj"
    log_dir = out_dir / "logs"

    mods = index_modules(repo_root)
    visited, deps, ext = compute_closure(mods, args.target)
    order, depth = topo_sort(visited, deps)

    # Mark modules transitively depending on Mathlib or OAI
    needs_full = {}
    for m in order:
        ldeps, edeps = deps[m]
        if any(e.startswith(("Mathlib.", "OAI.")) or e in ("Mathlib", "OAI") for e in edeps):
            needs_full[m] = True
        else:
            needs_full[m] = any(needs_full[d] for d in ldeps)

    heavy_set = load_heavy_set(repo_root)
    n_full = sum(1 for m in order if needs_full[m])
    n_pure = len(order) - n_full
    n_heavy = sum(1 for m in order if is_heavy_module(m, mods[m]["size"], heavy_set, needs_full[m]))

    ext_top = defaultdict(int)
    for e in ext:
        ext_top[e.split(".")[0]] += 1

    print(f"Indexed={len(mods)}  Target={args.target}  Closure={len(order)} "
          f"(pure={n_pure}, full_env={n_full}, heavy={n_heavy})  MaxDepth={max(depth.values())}")
    print(f"External direct imports: {dict(sorted(ext_top.items()))}")

    if args.only_mods:
        want = [x.strip() for x in args.only_mods.split(",") if x.strip()]
        for w in want:
            if w not in mods:
                raise RuntimeError(f"--only-mods module not found: {w}")
        plan = list(dict.fromkeys(want))
    else:
        plan = order

    if args.dry_run:
        print(f"DRY RUN: would build {len(plan)} module(s) into {obj_dir}")
        return

    # Verify Lean version
    ver = subprocess.check_output([args.lean_bin, "--version"], text=True).strip()
    print(f"Lean: {ver}")
    if not args.skip_version_check and EXPECTED_LEAN_COMMIT not in ver:
        raise RuntimeError(
            f"Expected Lean commit {EXPECTED_LEAN_COMMIT} (v4.34.1), got: {ver}\n"
            f"Pass --skip-version-check to override."
        )

    need_any_full = any(needs_full.get(m, True) for m in plan)
    pure_paths = [str(obj_dir)] + [str(pathlib.Path(p).resolve()) for p in args.extra_olean_path]
    full_paths = list(pure_paths)
    if need_any_full:
        if args.oai_dir is None or args.mathlib_pkgs is None:
            raise RuntimeError("--oai-dir and --mathlib-pkgs are required to build Mathlib/OAI modules.")
        full_paths.append(str(resolve_oai_lib_dir(args.oai_dir.resolve())))
        full_paths.extend(str(d) for d in resolve_mathlib_lib_dirs(args.mathlib_pkgs.resolve()))

    lp_pure = os.pathsep.join(pure_paths)
    lp_full = os.pathsep.join(full_paths)

    obj_dir.mkdir(parents=True, exist_ok=True)
    log_dir.mkdir(parents=True, exist_ok=True)

    # Filter already-fresh modules when --resume
    to_build = []
    skipped = 0
    for m in plan:
        info = mods[m]
        op = obj_dir / info["rel"].with_suffix(".olean")
        if args.resume and op.is_file() and op.stat().st_mtime >= info["src"].stat().st_mtime:
            skipped += 1
        else:
            to_build.append(m)

    print(f"Plan: {len(to_build)} to build, {skipped} skipped (jobs={args.jobs}, jobs_heavy={args.jobs_heavy})")
    if not to_build:
        return

    heavy_sem = threading.Semaphore(max(1, args.jobs_heavy))
    max_workers = max(1, args.jobs, args.jobs_heavy)
    base_env = os.environ.copy()
    stop_ev = threading.Event()
    lock = threading.Lock()
    done_cnt = 0
    failed = []
    t0 = time.time()

    def remove_sidecars(op: pathlib.Path):
        stem_str = str(op)
        base_no_ext = stem_str[:-6] if stem_str.endswith(".olean") else stem_str
        for p in (
            stem_str,
            stem_str + ".server",
            stem_str + ".private",
            base_no_ext + ".ir",
            base_no_ext + ".ir.sig",
        ):
            try:
                os.unlink(p)
            except FileNotFoundError:
                pass

    def build_one(m: str):
        nonlocal done_cnt
        if stop_ev.is_set():
            return
        info = mods[m]
        op = obj_dir / info["rel"].with_suffix(".olean")
        lp_file = log_dir / f"{m}.log"

        env = base_env.copy()
        nf = needs_full.get(m, True)
        env["LEAN_PATH"] = lp_full if nf else lp_pure

        if info["layer"] == "r6":
            cmd = [args.lean_bin, f"--root={info['src_root']}", "-o", str(op), str(info["src"])]
        else:
            cmd = [args.lean_bin, "-DrelaxedAutoImplicit=false", "-R", str(info["src_root"]),
                   "-o", str(op), str(info["src"])]

        heavy = is_heavy_module(m, info["size"], heavy_set, nf)
        if heavy:
            heavy_sem.acquire()
        try:
            if stop_ev.is_set():
                return
            op.parent.mkdir(parents=True, exist_ok=True)
            remove_sidecars(op)
            ts = time.time()
            with open(lp_file, "wb") as lf:
                rc = subprocess.call(cmd, stdout=lf, stderr=subprocess.STDOUT, env=env)
            dt = time.time() - ts
        finally:
            if heavy:
                heavy_sem.release()
        if rc == 0:
            with lock:
                done_cnt += 1
                if done_cnt <= 10 or done_cnt % 50 == 0 or done_cnt == len(to_build) or dt >= 15.0 or len(to_build) <= 20:
                    lsz = lp_file.stat().st_size
                    print(f"[{done_cnt}/{len(to_build)}] OK  {m} ({info['layer']}, {dt:.2f}s, log={lsz}B{' HEAVY' if heavy else ''})", flush=True)
        else:
            remove_sidecars(op)
            stop_ev.set()
            with lock:
                failed.append((m, rc, lp_file))
                print(f"FAIL {m} (rc={rc}, {dt:.2f}s) -- see {lp_file}", flush=True)
                try:
                    print(lp_file.read_text(errors="replace")[-2000:], flush=True)
                except OSError:
                    pass

    if args.only_mods:
        # Respect transitive topological order within the chosen subset (avoids races across skipped intermediates).
        order_idx = {m: i for i, m in enumerate(order)}
        to_build.sort(key=lambda m: order_idx.get(m, len(order)))
        for m in to_build:
            build_one(m)
    else:
        to_build_set = set(to_build)
        rem_deps = {}
        dependents = defaultdict(list)
        for m in to_build:
            ld = [d for d in deps.get(m, (parse_imports(mods[m]["src"]), []))[0] if d in to_build_set]
            rem_deps[m] = len(ld)
            for d in ld:
                dependents[d].append(m)
        ready_q = deque(sorted(m for m, k in rem_deps.items() if k == 0))
        in_flight = set()
        cond = threading.Condition()

        def worker_wrap(m):
            try:
                build_one(m)
            finally:
                with cond:
                    in_flight.discard(m)
                    if not stop_ev.is_set():
                        for nxt in dependents[m]:
                            rem_deps[nxt] -= 1
                            if rem_deps[nxt] == 0:
                                ready_q.append(nxt)
                    cond.notify_all()

        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as ex:
            futs = []
            with cond:
                while (ready_q or in_flight) and not stop_ev.is_set():
                    while ready_q and len(in_flight) < max_workers and not stop_ev.is_set():
                        m = ready_q.popleft()
                        in_flight.add(m)
                        futs.append(ex.submit(worker_wrap, m))
                    if in_flight and (not ready_q or len(in_flight) >= max_workers) and not stop_ev.is_set():
                        cond.wait(timeout=1.0)
            for f in futs:
                f.result()

    elapsed = time.time() - t0
    if failed:
        print(f"\nBUILD FAILED ({len(failed)} failure(s)) after {elapsed:.1f}s")
        sys.exit(1)
    print(f"\nBUILD COMPLETE: {done_cnt} built, {skipped} skipped in {elapsed:.1f}s -> {obj_dir}")


if __name__ == "__main__":
    main()
