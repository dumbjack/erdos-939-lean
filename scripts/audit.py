#!/usr/bin/env python3
"""Portable audit script for JSP-000780 (Erdos #939) / R31Closure.

Checks:
  1. Module-name uniqueness across all 13 layer source directories (3,227 modules).
  2. SHA256SUMS.txt verification for all tracked .lean source files.
  3. Comment- and string-stripped forbidden-token scan across all .lean files:
       sorry, axiom, native_decide, implemented_by, extern, unsafe, admit, partial
  4. Artifact existence / freshness (and log size when auditing a fresh build/ dir).
  5. Lean kernel environment audit on R31Closure (via `lean --run`):
       - counts loaded local modules out of 3,227
       - checks every constant in those 3,227 modules for axiomInfo / opaqueInfo /
         quotInfo / isUnsafe
       - runs transitive `Lean.collectAxioms` on every public theorem in key modules
         and asserts all axioms lie strictly in {propext, Classical.choice, Quot.sound}.
  6. Optional `leanchecker` pass (and optional `--fresh`).
"""
import argparse
import glob
import hashlib
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import defaultdict

from build_all import (
    LAYER_IDS,
    compute_closure,
    index_modules,
    resolve_mathlib_lib_dirs,
    resolve_oai_lib_dir,
)

FORBIDDEN_RE = re.compile(
    r"\b(sorry|axiom|native_decide|implemented_by|extern|unsafe|admit|partial)\b"
)

# Upstream formal-conjectures (Apache-2.0) dsimproc `primeFactorsEq` uses
# `(unsafe n.primeFactors.val.unquot)` at line 91 of `Data/Nat/Full.lean`.
# Always printed transparently; pass --strict to fail exit code on it.
KNOWN_UPSTREAM_TOKENS = {
    ("r6", "FormalConjecturesForMathlib.Data.Nat.Full", 91, "unsafe"),
}

DEFAULT_KEY_MODS = [
    "FinalAssembly",
    "FourFullEffectiveBound",
    "HigherFullExclusion",
    "R30Closure",
    "OddSieveCore",
    "CovNsCore",
    "OddSieve",
    "SquareParityHelpers",
    "OddCutoff",
    "R31Closure",
]


def strip_lean_comments_and_strings(src: str) -> str:
    """Replace Lean 4 line comments, nested block comments, and string literals with spaces."""
    out = []
    i, n = 0, len(src)
    depth = 0
    in_str = False
    while i < n:
        c = src[i]
        if in_str:
            if c == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif c == '"':
                in_str = False
                out.append(" ")
                i += 1
            elif c == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif depth > 0:
            if src[i:i + 2] == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif src[i:i + 2] == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            elif c == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if src[i:i + 2] == "--":
                j = src.find("\n", i)
                if j == -1:
                    break
                out.append("\n")
                i = j + 1
            elif src[i:i + 2] == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif c == '"':
                in_str = True
                out.append(" ")
                i += 1
            else:
                out.append(c)
                i += 1
    return "".join(out)


def check_sha256(repo_root: pathlib.Path):
    sha_file = repo_root / "SHA256SUMS.txt"
    if not sha_file.is_file():
        return False, "SHA256SUMS.txt not found"
    bad = []
    count = 0
    for line in sha_file.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected, rel = line.split("  ", 1)
        fp = repo_root / rel
        count += 1
        if not fp.is_file():
            bad.append((rel, "MISSING"))
            continue
        actual = hashlib.sha256(fp.read_bytes()).hexdigest()
        if actual != expected:
            bad.append((rel, "MISMATCH"))
    return len(bad) == 0, (count, bad)


def find_olean(rel: pathlib.Path, search_dirs):
    ore = rel.with_suffix(".olean")
    for d in search_dirs:
        p = d / ore
        if p.is_file():
            return p
    return None


def main():
    ap = argparse.ArgumentParser(description="Audit JSP-000780 (Erdos #939) / R31Closure.")
    ap.add_argument("--repo-root", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent.parent)
    ap.add_argument("--target", default="R31Closure")
    ap.add_argument("--oai-dir", type=pathlib.Path, default=None)
    ap.add_argument("--mathlib-pkgs", type=pathlib.Path, default=None)
    ap.add_argument("--out-dir", type=pathlib.Path, default=None)
    ap.add_argument("--extra-olean-path", action="append", default=[])
    ap.add_argument("--lean-bin", default=shutil.which("lean") or "lean")
    ap.add_argument("--leanchecker-bin", default=shutil.which("leanchecker") or "leanchecker")
    ap.add_argument("--key-mods", default=",".join(DEFAULT_KEY_MODS),
                    help="Comma-separated modules whose public theorems are checked via collectAxioms")
    ap.add_argument("--skip-sha256", action="store_true")
    ap.add_argument("--skip-logs", action="store_true", help="Do not require .log files (for read-only prebuilt checks)")
    ap.add_argument("--skip-freshness", action="store_true", help="Do not compare .olean mtime vs copied .lean mtime")
    ap.add_argument("--skip-lean", action="store_true", help="Run only static source checks (no .olean / Lean kernel check)")
    ap.add_argument("--run-leanchecker", action="store_true", help="Run leanchecker on --key-mods")
    ap.add_argument("--fresh", action="store_true", help="Pass --fresh to leanchecker (with --run-leanchecker)")
    ap.add_argument("--strict", action="store_true", help="Fail even on the known upstream dsimproc primeFactorsEq unsafe entry")
    args = ap.parse_args()

    t0 = time.time()
    repo_root = args.repo_root.resolve()
    out_dir = (args.out_dir or (repo_root / "build")).resolve()
    ok = True

    print("=== 1. Module indexing & transitive closure ===", flush=True)
    mods = index_modules(repo_root)
    visited, _, ext = compute_closure(mods, args.target)
    print(f"  Indexed={len(mods)}, Closure({args.target})={len(visited)}, External={len(ext)}, Duplicates=0")

    if not args.skip_sha256:
        print("\n=== 2. SHA256SUMS.txt verification ===", flush=True)
        sha_ok, info = check_sha256(repo_root)
        if not isinstance(info, tuple):
            print(f"  FAIL: {info}")
            ok = False
        else:
            cnt, bad = info
            print(f"  Verified={cnt}, Bad={len(bad)} {bad[:10]}")
            if not sha_ok:
                ok = False

    print("\n=== 3. Forbidden-token scan (comment/string-stripped) ===", flush=True)
    hits = []
    for m in sorted(visited):
        fp = mods[m]["src"]
        raw = fp.read_text(encoding="utf-8")
        if not FORBIDDEN_RE.search(raw):
            continue
        clean = strip_lean_comments_and_strings(raw)
        if FORBIDDEN_RE.search(clean):
            for lineno, line in enumerate(clean.splitlines(), 1):
                for match in FORBIDDEN_RE.finditer(line):
                    hits.append((mods[m]["layer"], m, lineno, match.group(1)))
    unexpected_hits = [h for h in hits if h not in KNOWN_UPSTREAM_TOKENS]
    known_hits = [h for h in hits if h in KNOWN_UPSTREAM_TOKENS]
    print(f"  SCANNED_LEAN_FILES={len(visited)} HITS={len(hits)} (unexpected={len(unexpected_hits)}, known_upstream={len(known_hits)})")
    for h in known_hits:
        print(f"    KNOWN-UPSTREAM [{h[0]}] {h[1]}:{h[2]} -> {h[3]} (dsimproc primeFactorsEq)")
    by_tok = defaultdict(int)
    for _, _, _, tok in unexpected_hits:
        by_tok[tok] += 1
    if unexpected_hits:
        print(f"  Unexpected by token: {dict(sorted(by_tok.items()))}")
        for h in unexpected_hits[:30]:
            print(f"    HIT [{h[0]}] {h[1]}:{h[2]} -> {h[3]}")
        if len(unexpected_hits) > 30:
            print(f"    ... ({len(unexpected_hits) - 30} more)")
        ok = False
    if args.strict and known_hits:
        ok = False

    if args.skip_lean:
        print(f"\nSTATIC AUDIT {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f}s")
        sys.exit(0 if ok else 1)

    search_dirs = []
    obj_dir = out_dir / "obj"
    if obj_dir.is_dir():
        search_dirs.append(obj_dir)
    for p in args.extra_olean_path:
        search_dirs.append(pathlib.Path(p).resolve())

    print("\n=== 4. Artifact existence & log audit ===", flush=True)
    missing, stale, nonempty_logs = [], [], []
    log_dir = out_dir / "logs"
    for m in sorted(visited):
        info = mods[m]
        op = find_olean(info["rel"], search_dirs)
        if op is None:
            missing.append(m)
        elif not args.skip_freshness and op.stat().st_mtime < info["src"].stat().st_mtime:
            stale.append(m)
        if not args.skip_logs:
            lp = log_dir / f"{m}.log"
            if not lp.is_file():
                nonempty_logs.append(f"{m}:MISSING")
            elif lp.stat().st_size != 0:
                nonempty_logs.append(f"{m}:{lp.stat().st_size}B")
    print(f"  Missing oleans: {len(missing)} {missing[:10]}")
    print(f"  Stale oleans: {len(stale)} {stale[:10]}")
    if not args.skip_logs:
        print(f"  Non-empty/missing logs: {len(nonempty_logs)} {nonempty_logs[:10]}")
    if missing or stale:
        ok = False
    # Note: r6 intentionally produces benign warnings on some files (e.g. unused vars); report count without failing build unless missing/stale.

    if missing:
        print("\nCannot run kernel audit with missing .olean files.")
        sys.exit(1)

    if args.oai_dir is None or args.mathlib_pkgs is None:
        raise RuntimeError("--oai-dir and --mathlib-pkgs are required for kernel audit.")

    full_paths = [str(d) for d in search_dirs]
    full_paths.append(str(resolve_oai_lib_dir(args.oai_dir.resolve())))
    full_paths.extend(str(d) for d in resolve_mathlib_lib_dirs(args.mathlib_pkgs.resolve()))
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(full_paths)
    env["PATH"] = f"{pathlib.Path(args.lean_bin).resolve().parent}{os.pathsep}{env.get('PATH', '')}"

    print("\n=== 5. Kernel constant-kind & transitive axiom audit ===", flush=True)
    key_mods = [x.strip() for x in args.key_mods.split(",") if x.strip()]
    with tempfile.TemporaryDirectory(prefix="jsp780_audit_") as td:
        mod_list_file = pathlib.Path(td) / "mods.txt"
        mod_list_file.write_text("\n".join(sorted(visited)) + "\n", encoding="utf-8")
        key_list_file = pathlib.Path(td) / "keys.txt"
        key_list_file.write_text("\n".join(key_mods) + "\n", encoding="utf-8")
        lean_script = pathlib.Path(td) / "check.lean"
        lean_script.write_text(f'''import Lean
open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def parseNameLines (path : System.FilePath) : IO (List Name) := do
  let txt ← IO.FS.readFile path
  return txt.splitOn "\\n" |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    |>.map (fun s => (s.splitOn ".").foldl Name.str Name.anonymous)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let localMods ← parseNameLines "{mod_list_file}"
  let keyMods ← parseNameLines "{key_list_file}"
  let env ← importModules #[{{ module := `{args.target} }}] {{}}
  let localSet : NameSet := localMods.foldl NameSet.insert {{}}
  let mut loaded := 0
  let mut localIdxs : Std.HashSet Nat := {{}}
  let header := env.header
  for i in [:header.moduleNames.size] do
    let mn := header.moduleNames[i]!
    if localSet.contains mn then
      loaded := loaded + 1
      localIdxs := localIdxs.insert i
  let knownDecls : List String := [
    "_private.FormalConjecturesForMathlib.Data.Nat.Full.0.Nat.primeFactorsEq.unsafe_1",
    "_private.FormalConjecturesForMathlib.Data.Nat.Full.0.Nat.primeFactorsEq.unsafe_impl_2"
  ]
  let strictMode : Bool := {"true" if args.strict else "false"}
  let mut constCnt := 0
  let mut susp := 0
  let mut knownSusp := 0
  let mut keyThms : Array (Name × Name) := #[]
  for (n, ci) in env.constants.map₁.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      if localIdxs.contains idx.toNat then
        constCnt := constCnt + 1
        let kind? : Option String := match ci with
          | .axiomInfo _ => some "axiomInfo"
          | .opaqueInfo _ => some "opaqueInfo"
          | .quotInfo _ => some "quotInfo"
          | _ => if ci.isUnsafe then some "unsafe" else none
        if let some k := kind? then
          let mn := header.moduleNames[idx.toNat]!
          if knownDecls.contains n.toString then
            knownSusp := knownSusp + 1
            IO.println s!"KNOWN-UPSTREAM [{{mn}}] {{k}}: {{n}}"
          else
            susp := susp + 1
            IO.println s!"SUSPICIOUS [{{mn}}] {{k}}: {{n}}"
        let mn := header.moduleNames[idx.toNat]!
        if keyMods.contains mn && !isPrivateName n && !n.isInternalDetail then
          match ci with
          | .thmInfo _ => keyThms := keyThms.push (mn, n)
          | _ => pure ()
    | none => pure ()
  IO.println s!"LOADED_LOCAL_MODULES={{loaded}}/{{localMods.length}} LOCAL_CONSTANTS={{constCnt}} UNEXPECTED_SUSPICIOUS={{susp}} KNOWN_UPSTREAM_SUSPICIOUS={{knownSusp}}"
  let mut bad := 0
  let sortedThms := keyThms.qsort (fun a b => a.1.toString < b.1.toString || (a.1 == b.1 && a.2.toString < b.2.toString))
  let ctx : Core.Context := {{ fileName := "", fileMap := default }}
  for (mn, n) in sortedThms do
    let (axsArr, _) ← (collectAxioms n : CoreM _).toIO ctx {{ env := env }}
    let axs := axsArr.toList.mergeSort (fun a b => a.toString < b.toString)
    let isBad := axs.any (fun a => !allowed.contains a)
    if isBad then
      bad := bad + 1
      IO.println s!"BAD [{{mn}}] {{n}} : {{axs}}"
    else if mn == `R31Closure || mn == `R30Closure || mn == `FinalAssembly then
      IO.println s!"OK  [{{mn}}] {{n}} : {{axs}}"
  IO.println s!"TOTAL_AUDITED_PUB_THMS={{sortedThms.size}} BAD={{bad}}"
  if loaded != localMods.length || susp > 0 || (strictMode && knownSusp > 0) || bad > 0 then
    IO.Process.exit 1
''', encoding="utf-8")
        t1 = time.time()
        proc = subprocess.run([args.lean_bin, "--run", str(lean_script)], env=env, text=True, capture_output=True)
        print(f"  lean --run exit={proc.returncode} wall={time.time() - t1:.1f}s")
        if proc.stdout:
            for line in proc.stdout.splitlines():
                print(" ", line)
        if proc.stderr:
            print("  STDERR:", proc.stderr[-1000:])
        if proc.returncode != 0:
            ok = False

    if args.run_leanchecker:
        print("\n=== 6. leanchecker ===", flush=True)
        for km in key_mods:
            cmd = [args.leanchecker_bin]
            if args.fresh:
                cmd.append("--fresh")
            cmd.append(km)
            tc = time.time()
            rc = subprocess.call(cmd, env=env)
            print(f"  leanchecker{' --fresh' if args.fresh else ''} {km}: rc={rc} ({time.time() - tc:.1f}s)", flush=True)
            if rc != 0:
                ok = False

    print(f"\nAUDIT {'PASS' if ok else 'FAIL'} in {time.time() - t0:.1f}s")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
