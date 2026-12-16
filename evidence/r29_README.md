# `r29_p2_overlap` — Pair-Overlap `Shape.square` Bounds for JSP-000780

Unconditional Lean 4.34.1 formalization upgrading `OAI.NumberTheory.Beal.Spectral.inequality` with the `(m = 0, m = 1)` Frobenius pair-overlap bonus at `p = 2` and applying it to the `Shape.square` cyclic bridge at `qPair = 11 / 4`.

## Main Exported Theorems (`JSP000780.PairOverlap`)

- `spectral_inequality_pair` (`PairSpectralInequality.lean`): pair-overlap spectral inequality retaining `(m = 0, m = 1)` overlap savings at `p = 2`.
- `pair_sum_master` (`PairFiberFourBounds.lean`): upgraded `Shape.square` master inequality at `qPair = 11 / 4` for coprime `Full 4` triples `a + b = c` (`0 < a, b`, `2 ^ 42 ≤ c`), adding `+(q - 2) / (q - 1) = +3 / 7` at `p = 2` when `v_2(c) = 0` (odd `c`) and `+(q - 2) / (4 * (q - 1)) = +3 / 28` when `v_2(c) = 4`.
- `odd_c_lt_pow65`: every coprime `Full 4` sum `a + b = c` (`0 < a, b`) with `¬ 2 ∣ c` satisfies `c < 2 ^ 65` (9-bit unconditional reduction from `2 ^ 74`).
- `even_c_lt_pow60`: every coprime `Full 4` sum `a + b = c` (`0 < a, b`) with `2 ∣ c` satisfies `c < 2 ^ 60` (2-bit unconditional reduction from `r27`'s `2 ^ 62`, 14 bits total from `2 ^ 74`).
- `all_four_targets_of_window65_even60`: reduces all four original JSP-000780 / Erdős #939 root targets to odd `c ∈ [2^42, 2^65)` and even `c ∈ [2^42, 2^60)` (stratified by `4 ≤ v_2(c) ≤ 11`).
- `all_four_targets_of_window50_and_narrow`: companion reduction taking any `c < 2 ^ 50` certificate (e.g. `r28_parallel_push/mask50`), leaving odd `c ∈ [2^50, 2^65)` and even `c ∈ [2^50, 2^60)` with `v_2(c) ∈ {4, 5, 6}` at `2^60, 2^57, 2^53`.

## Verification Summary (2026-12-16)

- **Toolchain**: Lean 4.34.1 (`lean-4.34.1-darwin_aarch64`, commit `5045d0056413266e57c625dcd7c365b10e377c52`).
- **Forbidden-token scan** (`sorry|axiom|native_decide|implemented_by|extern|unsafe|admit` in `src/`): `CLEAN (0 forbidden tokens)`.
- **Compiler** (`lean -DrelaxedAutoImplicit=false`): `0` errors, `0` warnings across all 3 modules (all `logs/*.log` are `0B`).
- **External kernel check** (`leanchecker`, run **without `--fresh`**): passed on all 3 modules (`logs/*.lc.log` are `0B`).
- **Dynamic axiom audit** (`Lean.collectAxioms`, saved to `logs/axioms.log`): `BAD=0` across all 258 theorem constants (`29` public, `172` private, remaining compiler-generated) and `48` definitions. All six headline theorems above depend strictly on `[propext, Classical.choice, Quot.sound]`.

| Module | Lines | Public thms | Private thms | All thm consts | Defs | `.olean` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `PairOverlapJet.lean` | 1,238 | 20 | 56 | 90 | 19 | 5.4M |
| `PairSpectralInequality.lean` | 555 | 1 | 40 | 44 | 16 | 2.2M |
| `PairFiberFourBounds.lean` | 1,450 | 8 | 76 | 124 | 13 | 5.9M |
| **Total** | **3,243** | **29** | **172** | **258** | **48** | **13.5M** |

## Scope & Remaining Gap

This package is local-only and does **not** by itself close the four original root targets. After combining with a `c < 2 ^ 50` certificate, the remaining gap is:
1. Odd `c ∈ [2^50, 2^65)`.
2. Even `c ∈ [2^50, 2^60)` with `v_2(c) ∈ {4, 5, 6}` (addressed separately in `r30_even_closure/`).
