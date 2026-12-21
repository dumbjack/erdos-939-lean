# `erdos-939-lean` — Lean 4 Formalization of Erdős Problem #939 (JSP-000780)

**Public release · Full build and automated audit passed.** The Colab run built all 3,227 local modules with Lean 4.34.1 and audited 116 public theorems, including the final theorem and all four projections. [Selected verification output](evidence/colab-verification.txt) records the results and the limits of the separate fresh replay.

The mathematical exclusion appears in [OpenAI, Corollary 7.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3014-L3018). The proof here combines upstream OpenAI results with local bounds and finite sieves. It rules out two coprime positive r-full summands with an r-full sum for every r ≥ 4. At r = 4 this refutes the universal question about r − 2 summands. It makes no classification claim for larger sets of summands.

**Human-directed project · AI-generated Lean proofs**

Hong Haomiao (洪浩淼, [@dumbjack](https://github.com/dumbjack)) selected the problem, defined the criteria for ranking research problems, and organized the multi-agent workflow. He maintains this repository and provided the computing resources and model budget.

AI agents generated the local Lean proofs, combining results from OpenAI’s Lean library with additional bounds and finite sieves. The maintainer relies on the reported mechanical checks. He has not independently reviewed the mathematical argument and does not claim to understand the full proof.

## Main Theorem (`layers/r31/closure/src/R31Closure.lean`)

```lean
theorem JSP000780.R31Closure.jsp000780_all_four_targets :
    Target_JSP000780_FourFull ∧ Target_JSP000780_HigherPowerful ∧
    Erdos939.Erdos939Sums 4 = ∅ ∧ ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty)
```

Projections exported in the same namespace:

- `target_four_full : Target_JSP000780_FourFull`
- `target_higher_powerful : Target_JSP000780_HigherPowerful`
- `erdos939_sums_four_eq_empty : Erdos939.Erdos939Sums 4 = ∅`
- `not_forall_erdos939_nonempty : ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty)`
- `no_odd_four_full_sum_50_65 : OddC50To65Remaining`

> **Note on `HasSquareFrameTwo`:** The conditional `r30` hypothesis `HasSquareFrameTwo` (`L ≤ 2` framing for `Shape.square`) is **false / obstructed** and is **not** used by `R31Closure`.

## Repository Contents

This repository contains **source only** (no compiled `.olean` binaries) for the exact transitive import closure of `R31Closure` (**3,227** `.lean` files, **280.56 MiB** uncompressed, 0 duplicate module names, max DAG depth 19: `3,199` pure-kernel modules and `28` modules requiring `Mathlib`/`OAI`).

| Layer | `.lean` Files | Size | Lean Flags | Role |
| --- | ---: | ---: | --- | --- |
| `layers/r6/src` | 191 | 1.47 MiB | `--root=<src>` | Formal Conjectures `Full` defs, Witt/contact/height-42 base (`FinalAssembly`) |
| `layers/r21/src` | 1 | 0.01 MiB | `-DrelaxedAutoImplicit=false -R <src>` | Unconditional effective 4-full bound `c < 2^74` (`FourFullEffectiveBound`) |
| `layers/r23/src` | 1 | 0.04 MiB | `-DrelaxedAutoImplicit=false -R <src>` | Higher-full exclusion (`HigherFullExclusion`) |
| `layers/r24/src` | 220 | 1.68 MiB | `-DrelaxedAutoImplicit=false -R <src>` | 5-full closure & `Mask51` sieve |
| `layers/r27/src` | 3 | 0.09 MiB | `-DrelaxedAutoImplicit=false -R <src>` | Sharp fiber-4 & ratio / 2-adic side filters |
| `layers/r28_mask50/src` | 653 | 16.62 MiB | `-DrelaxedAutoImplicit=false -R <src>` | Pure-kernel `Mask50` (`c < 2^50`) & `Mixed445` sieves |
| `layers/r29/src` | 3 | 0.17 MiB | `-DrelaxedAutoImplicit=false -R <src>` | Overlap & mixed `(4,4,6)` reductions |
| `layers/r30/sieve/src` | 649 | 61.69 MiB | `-DrelaxedAutoImplicit=false -R <src>` | Even-`c` pure-kernel sieve modules (`Ev4`/`Ev5`/`Ev6`) |
| `layers/r30/analytic/src` | 3 | 0.16 MiB | `-DrelaxedAutoImplicit=false -R <src>` | Even-`c` & `c ≥ 2^65` analytic cutoffs |
| `layers/r30/closure/src` | 1 | 0.01 MiB | `-DrelaxedAutoImplicit=false -R <src>` | Reduction to `OddC50To65Remaining` (`R30Closure`) |
| `layers/r31/sieve/src` | 1,499 | 198.56 MiB | `-DrelaxedAutoImplicit=false -R <src>` | Odd-`c` pure-kernel sieve (3 bands, 6 buckets, Case 1/2, `OddSieve`) |
| `layers/r31/analytic/src` | 2 | 0.05 MiB | `-DrelaxedAutoImplicit=false -R <src>` | `OddCutoff` (`oddB`, 77 families) & `SquareParityHelpers` |
| `layers/r31/closure/src` | 1 | 0.01 MiB | `-DrelaxedAutoImplicit=false -R <src>` | Final closure of all 4 root targets (`R31Closure`) |
| **Total** | **3,227** | **280.56 MiB** | | |

- **Omitted unused files** (present in the original working tree outside the `R31Closure` transitive closure): 2 modules in `r30/sieve` (`Ev4B10`, `Ev4B22`) and 46 modules in `r6`.
- **Generators & manifests:** Bundled alongside `layers/r24/`, `layers/r28_mask50/`, `layers/r30/sieve/`, and `layers/r31/sieve/`. Three generator scripts (`layers/r28_mask50/gen_mask50.py`, `layers/r28_mask50/gen_mixed445.py`, `layers/r31/sieve/gen_odd_sieve.py`) had their single hardcoded `BASE` path updated to resolve relative to `__file__`; all 3,227 `.lean` files are **byte-for-byte unmodified** and checksummed in `SHA256SUMS.txt`.
- **Pinned upstream dependencies (`oai_deps/`):**
  - **Lean toolchain:** `leanprover/lean4:v4.34.1` (commit `5045d0056413266e57c625dcd7c365b10e377c52`).
  - **`openai/math`:** commit `d8a83e95f2784780115951f4e26343f0de305676` (63 direct `OAI.*` imports in `oai_deps/oai_imports.txt`; the transitive Beal closure spans `OAI/{Combinatorics,LinearAlgebra,NumberTheory,RingTheory,SetTheory}` and depends only on Mathlib + its 8 standard transitive packages).
  - **`mathlib4`:** commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (18 direct `Mathlib.*` imports in `oai_deps/mathlib_imports.txt`; full 9-package pin in `oai_deps/lake-manifest.json`).
  - **`oai_deps/lakefile.toml`:** minimal Mathlib-only Lake configuration replacing `openai/math`'s 35-dependency root `lakefile.lean` so only the required Beal closure is built.
- **Portable scripts:**
  - `reproduce.sh` — end-to-end toolchain check, `openai/math` sparse checkout + Mathlib cache fetch + `OAI` build, full local build, and audit.
  - `scripts/build_all.py` — dependency-aware topological builder with per-layer flags, minimal `LEAN_PATH` for pure-kernel modules, heavy-module concurrency throttling, and `--resume`.
  - `scripts/audit.py` — SHA-256 verification, comment/string-stripped forbidden-token scan across all 3,227 `.lean` files, kernel constant-kind scan (`axiomInfo`/`opaqueInfo`/`quotInfo`/`isUnsafe`), transitive `Lean.collectAxioms` check, and optional `--run-leanchecker [--fresh]`.
- **Evidence (`evidence/`):** Layer READMEs, `r31` axiom log, `r6` manifests/status, and `full_3227_audit_summary.txt` (with 4 host-local paths redacted in `evidence/r28_README.md`).

## Reproducing the Build

### 1. From scratch (clones `openai/math` and fetches Mathlib cache)

Requires `git`, `python3`, and `elan` (or Lean 4.34.1 on `PATH`).

```bash
gh repo clone dumbjack/erdos-939-lean
cd erdos-939-lean
./reproduce.sh
```

By default, `reproduce.sh` sets `JOBS=2 JOBS_HEAVY=1` (safe for 16 GiB RAM; peak observed single-module RSS in `r31` is `6,717 MB` on `BSplit_28`). On a 32 GiB+ Linux/WSL2 host, you can raise concurrency:

```bash
JOBS=4 JOBS_HEAVY=2 ./reproduce.sh /path/to/workspace
```

Compiled artifacts require ~5 GB of free disk space (plus Mathlib cache and `OAI` `.olean`s). Builds are resumable via `--resume`.

### 2. Fast path with prebuilt `OAI` and `mathlib`

```bash
OAI_DIR=/path/to/oai_beal_prebuilt \
MATHLIB_PKGS=/path/to/.lake/packages \
JOBS=2 JOBS_HEAVY=1 ./reproduce.sh /path/to/workspace
```

### 3. Auditing an existing build

```bash
python3 scripts/audit.py \
  --oai-dir /path/to/oai_beal_prebuilt \
  --mathlib-pkgs /path/to/.lake/packages \
  --out-dir /path/to/workspace/build
```

Pass `--strict` to also fail on the single known upstream `dsimproc` entry described below, or `--run-leanchecker --fresh` to invoke `leanchecker --fresh` on key modules.

## Verification & Caveats

- **`r31` build & audit (2026-12-16 CST, 16 GiB Apple Silicon Mac):** `1,502 / 1,502` `.olean`s compiled (`0` warnings/errors, `0 B` logs; cumulative module `real` `10,225.0s`, peak RSS `6,717 MB @ BSplit_28`). `r31` Tier-1 `leanchecker` (no `--fresh`) passed `6/6` (`OddSieveCore`, `CovNsCore`, `OddSieve`, `SquareParityHelpers`, `OddCutoff`, `R31Closure`, `85.5s` sum). The remaining `1,496` generated `r31` sieve modules are **compiled-only** (no `leanchecker`).
- **Pre-upload full 3,227-module audit & smoke compile:**
  - `scripts/build_all.py` smoke-compiled 6 representative modules (`FormalConjecturesForMathlib.Data.Nat.Full`, `FormalConjecturesForMathlib.Data.Nat.Prime.Finset`, `FinalAssembly`, `FourFullEffectiveBound`, `OddSieve`, `R31Closure`) in `27.6s` with `0` errors (non-empty logs on `FinalAssembly` and `FourFullEffectiveBound` are inline `#print axioms` output).
  - `scripts/audit.py` verified all `3,227/3,227` SHA-256 digests (`0` bad), loaded `3,227/3,227` local modules (`26,403` constants), and ran transitive `Lean.collectAxioms` on `116` public theorems across 10 key modules (`BAD=0`; all strictly within `[Classical.choice, Quot.sound, propext]`).
  - **Single upstream `unsafe` token:** Across all `3,227` `.lean` files, the forbidden-token scan (`sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `admit`, `partial`) finds exactly **1** hit: `layers/r6/src/FormalConjecturesForMathlib/Data/Nat/Full.lean:91`, inside the verbatim upstream `formal-conjectures` `dsimproc primeFactorsEq` (`(unsafe n.primeFactors.val.unquot)`), producing the sole **2** flagged kernel entries out of `26,403` local constants (`_private.FormalConjecturesForMathlib.Data.Nat.Full.0.Nat.primeFactorsEq.unsafe_1` and `.unsafe_impl_2`). `dsimproc` is a metaprogramming definitional-equality procedure whose output is kernel-checked and outside theorem axiom dependencies; there are **0** hits and **0** suspicious constants across the remaining `3,226` files.
- **Historical `r6` `leanchecker` timeout:** `evidence/r6_checker-status.json` records `exit: 124` (`TIMEOUT` at ~35s) for `Mask42` and `IntegratedAssembly`; treat those as unverified by `leanchecker --fresh`.
- **Colab rebuild and self-audit (recorded 2026-12-17).** The run fetched the pinned OpenAI source and Mathlib cache, built 3,227 modules from source with zero skipped, and passed the default audit. The separate optional `leanchecker --fresh` cell recorded passes for `OddSieveCore`, `CovNsCore` and `OddSieve`. Seven further results, including `R31Closure`, were unavailable. No independent review is claimed.
- **Statement correspondence.** [Targets](layers/r6/src/Targets.lean#L47-L71) defines both two-summand propositions. [TargetSourceAdapters](layers/r6/src/TargetSourceAdapters.lean#L70-L121) proves equivalence at r = 4 and derives the negation of the universal statement. Maintainer review is pending.

## Acknowledgments & Upstream Licenses

- Built on `openai/math` (Apache-2.0) and `leanprover-community/mathlib4` (Apache-2.0).
- `layers/r6/src/FormalConjecturesForMathlib/` contains verbatim files from The Formal Conjectures Authors (Copyright 2025, Apache-2.0).
- Licensing of the original proof files remains pending.
