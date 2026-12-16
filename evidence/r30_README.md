# `r30_parallel_push` — JSP-000780 (Erdős #939)

**Status:** `DEV_COMPILED_PARTIAL` (4 original root targets reduced strictly to odd `c ∈ [2^50, 2^65)`; all even `c` unconditionally eliminated).
**Date:** 2026-12-16 (CST, UTC+8)
**Toolchain:** Lean 4.34.1 (`lean-4.34.1-darwin_aarch64`), Mathlib + prebuilt `openai/math` Beal package (read-only).
**Scope hygiene:** All new/modified files live exclusively inside `r30_parallel_push/`. Upstream directories (`r27_sharp_fiber4/`, `r28_parallel_push/`, `r29_p2_overlap/`, `r24_five_full_closure/`, `r23_higher_full_bounds/`, `r21_unconditional_bounds/`, `r6/`, `oai_beal_prebuilt/`) are imported strictly read-only and were not modified.

## Main Results (`closure/src/R30Closure.lean`, namespace `JSP000780.R30Closure`)

1. **`not_two_pow_six_dvd_c`**: No coprime 4-full sum `a + b = c` (`0 < a, b`) satisfies `2^6 ∣ c`.
2. **`not_two_pow_five_dvd_c`**: No coprime 4-full sum `a + b = c` (`0 < a, b`) satisfies `2^5 ∣ c`.
3. **`not_two_dvd_c`**: **No coprime 4-full sum `a + b = c` (`0 < a, b`) satisfies `2 ∣ c`** — eliminates **all even `c`** unconditionally.
   - `c < 2^50` and `¬ (2^7 ∣ c)` via read-only `Mask50Closure` (`r28_parallel_push`).
   - `v_2(c) = 6`, `[2^50, 2^53)` via `Ev6` + `even_c_stratified_lt`.
   - `v_2(c) = 5`, `[2^50, 2^57)` via `Ev5` + `even_c_stratified_lt`.
   - `v_2(c) = 4`, `[2^50, 2^58)` via `Ev4` + `even_c_v4_lt_pow58` (`PosPairFiberFourBounds`).
4. **`all_four_targets_of_odd50_65`** & **`all_four_targets_of_odd50_65_simple`**: Reduces all four original root targets (`Target_JSP000780_FourFull`, `Target_JSP000780_HigherPowerful`, `Erdos939.Erdos939Sums 4 = ∅`, `¬ ∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty`) strictly to `OddC50To65Remaining`:
   - Odd `c ∈ [2^50, 2^65)` (upper bound `odd_c_lt_pow65` from read-only `r29_p2_overlap`), `2 ∣ a`, `¬ 2 ∣ c`, `¬ Full 5 c`, plus side filters: `9b ≤ a → c < 2^62`, `99b ≤ a → c < 2^55`, `b ≤ a → ¬ 2^29 ∣ a`, `4b ≤ a → ¬ 2^16 ∣ a`, `9b ≤ a → ¬ 2^12 ∣ a`.
5. **`all_four_targets_of_frame_two_and_odd50_55`**: Conditional on `HasSquareFrameTwo` (a length `L ≤ 2` framing bound for `Shape.square`), reduces all four original root targets to odd `c ∈ [2^50, 2^55)` (using `odd_c_lt_pow55_of_frame_two`).

## Modules & Verification Tiers

All 655 `.lean` files compile to 655 `.olean` files with `-DrelaxedAutoImplicit=false` and **0 non-empty `.log` files** (0 warnings/errors).

### Tier 1: Handwritten Modules (`lean -DrelaxedAutoImplicit=false` + `leanchecker`, no `--fresh`)

| Module | Lines | Bytes | Build `.log` | `leanchecker` `.lc.log` (no `--fresh`) | Key Exports |
| --- | ---: | ---: | --- | --- | --- |
| `sieve/src/EvenV2Core.lean` | 364 | 18,315 | PASS (0 B) | PASS (0 B) | `even_v2_no_coprime_sum`, `even_v2_no_sum_of_div`, `allOdd_cover_range`, `bucketMainOK_sound` |
| `analytic/src/PosWeightPairOverlap.lean` | 829 | 46,744 | PASS (0 B) | PASS (0 B) | `PosPairCond`, `posPairBonus`, `flagOverlap_pairExt`, `eventually_priced_pos_step1` |
| `analytic/src/PosPairSpectralInequality.lean` | 555 | 28,565 | PASS (0 B) | PASS (0 B) | `localBonusExt`, `BoundPairExt`, `SpectralInequalityPairExt`, `spectral_inequality_pairExt` |
| `analytic/src/PosPairFiberFourBounds.lean` | 1,673 | 95,163 | PASS (0 B) | PASS (0 B) | `twoGainV4Ext` (`1.93904`; `gPsiV4 = 0.50819`, `gBonV4 = 0.15561`), `posPair_sum_master`, `even_c_v4_lt_pow58`, `even_c_lt_pow58`, `all_four_targets_of_window50_even58`, `HasSquareFrameTwo`, `odd_c_lt_pow55_of_frame_two`, `all_four_targets_of_frame_two_and_odd55` |
| `closure/src/R30Closure.lean` | 217 | 11,529 | PASS (0 B, 7s) | PASS (0 B, 22s) | `not_two_pow_six_dvd_c`, `not_two_pow_five_dvd_c`, `not_two_dvd_c`, `OddC50To65Remaining`, `all_four_targets_of_odd50_65`, `all_four_targets_of_odd50_65_simple`, `all_four_targets_of_frame_two_and_odd50_55` |
| **Total** | **3,638** | **200,316** | **5/5 (0 B)** | **5/5 (0 B)** | |

### Tier 2: Generated Dyadic Sieve Certificates (compiled-only, no `leanchecker`)

Per user preference to skip long per-module `leanchecker` loops on generated sieve files, the 650 generated modules were checked via `lean -DrelaxedAutoImplicit=false`, transitive `Lean.collectAxioms`, kernel constant-kind inspection, and comment/string-stripped forbidden-token scanning (no `leanchecker` run).

| Certificate | `v_2(c)` & Range | `MOD` / `M` | Modules (waves) | Build Time (`P`) | Main Theorem (`JSP000780.Finite`) |
| --- | --- | --- | --- | --- | --- |
| `Ev6` | `v_2(c) = 6`, `[2^50, 2^53)` | `384` / `400009` | `109` (`[15, 28, 30, 33, 2, 1]`) | `236.1s` (`P=4`, pre-chunking) | `ev6_no_coprime_sum` |
| `Ev5` | `v_2(c) = 5`, `[2^50, 2^57)` | `192` / `800119` | `215` (`[9, 28, 61, 90, 26, 1]`) | `187.8s` (`P=3`, chunked `\|\|\|`) | `ev5_no_coprime_sum` |
| `Ev4` | `v_2(c) = 4`, `[2^50, 2^58)` | `96` / `1600033` | `326` (`[9, 28, 73, 156, 59, 1]`) | `289.6s` (`P=3`, chunked `\|\|\|`) | `ev4_no_coprime_sum` |

Notes:
- `Ev5` stats (`sieve/logs/gen_Ev5.out`): `fuels=(9742, 1351, 362, 141)`, `#odds=37957`, `#c=11098`, `pairs=128`, `rows=17397`, `hits=39029`, `true_hits=0`, generated in `1.76s`.
- `Ev4` stats (`sieve/logs/gen_Ev4.out`): `fuels=(11585, 1552, 406, 156)`, `#odds=45378`, `#c=16947`, `pairs=64`, `rows=20876`, `hits=94252`, `true_hits=0`, generated in `6.36s`.
- Two generated bucket modules (`Ev4B10`, `Ev4B22`) are not imported by `Ev4.lean` (those residue classes only appear on the iterated side); both still compiled cleanly (`0 B` log), import cleanly standalone, and passed the forbidden-token scan.

## Audits

- **Transitive axiom audit (`closure/logs/axioms.log`)**:
  - `LOADED_R30_MODULES=653/655`, `R30_CONSTANTS=4669`, `SUSPICIOUS_DECLS=0` (zero `axiomInfo`, `opaqueInfo`, `quotInfo`, or `isUnsafe` constants across all 653 modules loaded by `R30Closure`).
  - `TOTAL_AUDITED_PUB_THMS=45`, `BAD=0` across `EvenV2Core` (14), `PosWeightPairOverlap` (11), `PosPairSpectralInequality` (2), `PosPairFiberFourBounds` (9), `Ev6` (1), `Ev5` (1), `Ev4` (1), and `R30Closure` (6). (Includes 8 compiler-generated `.eq_1`/`.eq_def` equational theorems; 37 explicitly declared public theorems.) Every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Forbidden-token scan** (comment- and string-stripped regex `sorry|axiom|native_decide|implemented_by|extern|unsafe|admit|partial`): `SCANNED_LEAN_FILES=655 HITS=0`.
- **Read-only baseline check**: `r27_sharp_fiber4` (`11:55:05`), `r28_parallel_push` (`13:13:08`), and `r29_p2_overlap` (`13:37:30`) timestamps remained untouched.
- **Caveat**: `leanchecker` was **not** invoked with `--fresh`, and the 650 generated sieve `.olean`s were **not** re-checked with `leanchecker` (only compiled by `lean -DrelaxedAutoImplicit=false`).

## Rebuild Commands

```bash
# 1. Sieve certificates (run inside r30_parallel_push/sieve)
JOBS=3 ./build_v2.sh Ev6
JOBS=3 ./build_v2.sh Ev5
JOBS=3 ./build_v2.sh Ev4

# 2. Analytic positive-weight pair-overlap modules (run inside r30_parallel_push/analytic)
./build_one.sh

# 3. Closure + leanchecker (run inside r30_parallel_push/closure)
./build_closure.sh
```

## Remaining Gap

Only strictly odd `c ∈ [2^50, 2^65)` (with `2 ∣ a`, `¬ Full 5 c`, and the `r27` ratio/`2`-adic filters) remains between `R30Closure` and closing all four original JSP-000780 targets. Proving `HasSquareFrameTwo` (length `L ≤ 2` framing for `Shape.square`) would narrow the odd-`c` upper cutoff immediately from `2^65` to `2^55`.
