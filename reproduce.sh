#!/usr/bin/env bash
set -euo pipefail

# End-to-end reproducible build and audit for JSP-000780 (Erdos #939) / R31Closure.
#
# Usage:
#   ./reproduce.sh [WORKSPACE_DIR]
#
# Environment overrides:
#   OAI_DIR       Path to prebuilt OAI project root (containing .lake/build/lib/lean/OAI)
#                 or the lib/lean directory itself. When set together with MATHLIB_PKGS,
#                 skips cloning openai/math and rebuilding OAI.
#   MATHLIB_PKGS  Path to mathlib .lake/packages directory (pinned to mathlib rev
#                 d13f23b723b8a846827a245b89c10fc7d3f11612).
#   JOBS          Parallel workers for light pure-kernel modules (default: 2).
#   JOBS_HEAVY    Parallel workers for heavy / Mathlib+OAI modules (default: 1).
#                 (Keep JOBS_HEAVY=1 on 16 GiB hosts; peak single-module RSS is ~6.7 GiB.)
#   RUN_AUDIT     Set to 0 to skip post-build scripts/audit.py (default: 1).

REPO="$(cd "$(dirname "$0")" && pwd)"
WORK="${1:-$REPO/build/workspace}"
mkdir -p "$WORK"
WORK="$(cd "$WORK" && pwd)"

JOBS="${JOBS:-2}"
JOBS_HEAVY="${JOBS_HEAVY:-1}"
RUN_AUDIT="${RUN_AUDIT:-1}"

EXPECTED_COMMIT="5045d0056413266e57c625dcd7c365b10e377c52"
OAI_COMMIT="d8a83e95f2784780115951f4e26343f0de305676"

if command -v elan >/dev/null 2>&1; then
  if ! (cd "$REPO" && lean --version 2>/dev/null | grep -qF "$EXPECTED_COMMIT"); then
    echo "Installing leanprover/lean4:v4.34.1 via elan..."
    elan toolchain install leanprover/lean4:v4.34.1
  fi
  LEAN_BIN="$(cd "$REPO" && elan which lean)"
  export PATH="$(dirname "$LEAN_BIN"):$PATH"
elif command -v lean >/dev/null 2>&1 && lean --version | grep -qF "$EXPECTED_COMMIT"; then
  LEAN_BIN="$(command -v lean)"
else
  echo "ERROR: Lean 4.34.1 (commit $EXPECTED_COMMIT) not found in PATH and elan is unavailable." >&2
  exit 1
fi

if [[ -n "${OAI_DIR:-}" && -n "${MATHLIB_PKGS:-}" ]]; then
  echo "Using prebuilt OAI_DIR=$OAI_DIR and MATHLIB_PKGS=$MATHLIB_PKGS"
else
  OAI_REPO="$WORK/openai-math"
  OAI_LEAN="$OAI_REPO/lean"
  if [[ ! -d "$OAI_REPO/.git" ]]; then
    echo "Cloning openai/math (sparse checkout of lean/OAI) at $OAI_COMMIT..."
    git clone --filter=blob:none --no-checkout https://github.com/openai/math.git "$OAI_REPO"
    git -C "$OAI_REPO" sparse-checkout init --cone
    git -C "$OAI_REPO" sparse-checkout set lean/OAI
  fi
  git -C "$OAI_REPO" fetch --depth 1 origin "$OAI_COMMIT" || true
  git -C "$OAI_REPO" checkout --detach "$OAI_COMMIT"

  # Replace the full 35-dependency openai/math Lake config with the minimal
  # mathlib-only config sufficient for the Beal transitive closure.
  rm -f "$OAI_LEAN/lakefile.lean" "$OAI_LEAN/lakefile.toml" "$OAI_LEAN/lake-manifest.json" "$OAI_LEAN/OAI.lean"
  cp "$REPO/lean-toolchain" "$OAI_LEAN/lean-toolchain"
  cp "$REPO/oai_deps/lakefile.toml" "$OAI_LEAN/lakefile.toml"
  cp "$REPO/oai_deps/lake-manifest.json" "$OAI_LEAN/lake-manifest.json"

  (
    cd "$OAI_LEAN"
    echo "Fetching precompiled Mathlib cache..."
    lake exe cache get
    echo "Building required OAI (63) and Mathlib (18) modules..."
    # shellcheck disable=SC2046
    lake build $(cat "$REPO/oai_deps/oai_imports.txt" "$REPO/oai_deps/mathlib_imports.txt")
  )
  OAI_DIR="$OAI_LEAN"
  MATHLIB_PKGS="$OAI_LEAN/.lake/packages"
fi

echo "Building all 3,227 local modules for R31Closure..."
python3 "$REPO/scripts/build_all.py" \
  --repo-root "$REPO" \
  --lean-bin "$LEAN_BIN" \
  --oai-dir "$OAI_DIR" \
  --mathlib-pkgs "$MATHLIB_PKGS" \
  --out-dir "$WORK/build" \
  --jobs "$JOBS" \
  --jobs-heavy "$JOBS_HEAVY" \
  --resume

if [[ "$RUN_AUDIT" == "1" ]]; then
  echo "Running full source + kernel audit..."
  python3 "$REPO/scripts/audit.py" \
    --repo-root "$REPO" \
    --oai-dir "$OAI_DIR" \
    --mathlib-pkgs "$MATHLIB_PKGS" \
    --out-dir "$WORK/build"
fi
