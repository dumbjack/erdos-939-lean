# `r31_parallel_push` — JSP-000780 (Erdős #939)

**Status:** `LOCAL_COMPLETE` — all **4 original root targets** unconditionally closed and compiled (`1,502 / 1,502` `.olean`s, `0` warnings/errors, `0 B` logs, `audit_r31.py` PASS). See Verification Tiers & Caveats below (no `leanchecker --fresh`; `1,496` generated sieve modules are compiled-only).
**Date:** 2026-12-16 (CST, UTC+8)
**Toolchain:** Lean 4.34.1 (`lean-4.34.1-darwin_aarch64`, commit `5045d0056413266e57c625dcd7c365b10e377c52`), Mathlib (`d13f23b723b8a846827a245b89c10fc7d3f11612`), and prebuilt `openai/math` Beal package (`d8a83e95f2784780115951f4e26343f0de305676`, read-only).
**Host:** Apple Silicon Mac (`10` cores: `4` P + `6` E, `16 GiB` RAM, directory size `2.7G`).
**Scope hygiene:** All new and modified files live exclusively inside `r31_parallel_push/`. Upstream directories (`r30_parallel_push/`, `r29_p2_overlap/`, `r28_parallel_push/`, `r27_sharp_fiber4/`, `r24_five_full_closure/`, `r23_higher_full_bounds/`, `r21_unconditional_bounds/`, `r6/`, `oai_beal_prebuilt/`) are imported strictly read-only and were not modified (all 9 directory timestamps verified unchanged).

## Main Results (`closure/src/R31Closure.lean`, namespace `JSP000780.R31Closure`)

1. **`no_odd_four_full_sum_50_65 : OddC50To65Remaining`**: Unconditionally eliminates the sole remaining region from `r30_parallel_push` — odd `c ∈ [2^50, 2^65)` with `2 ∣ a`, `¬ Full 5 c`, and the `r27` ratio/`2`-adic side filters.
   - `OddCutoff` reduces every surviving odd `c` to `c < oddB = 32792506922539074408` and 77 explicit parameterized families (`oddFamilies`).
   - `SquareParityHelpers` performs the `2`-adic decomposition of `a`, Case 1/Case 2 factorizations (`(sq, sq, *)` and `(sq, *, sq)`), quadratic-residue divisor constraints (`{1, 7} mod 8`, `{1} mod 4`, `{1, 3} mod 8`), and prime-exponent-1 exclusion for `5 ∥ Y`.
   - `OddSieve` completes the pure-kernel 3-band (`[2^50, 2^55)`, `[2^55, 2^62)`, `[2^62, oddB)`), 6-bucket, mod-240 exclusion plus Case 1 (sole coprime hit `Y = 3404906385` with `5 ∥ Y`) and Case 2 (`0` coprime solutions).
2. **`jsp000780_all_four_targets`**: Simultaneous unconditional proof of all four original root targets via `all_four_targets_of_odd50_65 no_odd_four_full_sum_50_65`:
   - **`target_four_full : Target_JSP000780_FourFull`**
   - **`target_higher_powerful : Target_JSP000780_HigherPowerful`**
   - **`erdos939_sums_four_eq_empty : Erdos939.Erdos939Sums 4 = ∅`**
   - **`not_forall_erdos939_nonempty : ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty)`**

> **Honest note on `HasSquareFrameTwo`:** The conditional `r30` hypothesis `HasSquareFrameTwo` (`L ≤ 2` framing for `Shape.square`) is **false / obstructed** and is **not** used here. `R31Closure` closes the full unconditional `c ∈ [2^50, 2^65)` gap directly via `all_four_targets_of_odd50_65`.

## Modules & Verification Tiers

All **1,502** `.lean` files (`1,499` sieve + `2` analytic + `1` closure) compile to **1,502** `.olean` files with `-DrelaxedAutoImplicit=false`, **0 missing**, **0 stale**, and **0 non-empty/missing `.log` files** (0 warnings/errors).

### Tier 1: `lean -DrelaxedAutoImplicit=false` + `leanchecker` (no `--fresh`) — 6 Modules

Covers all 4 handwritten modules (`OddSieveCore`, `SquareParityHelpers`, `OddCutoff`, `R31Closure`) plus the 2 key generated sieve entry/witness modules (`CovNsCore`, `OddSieve`).

| Module | Origin | Lines | Bytes | Build (`real` / RSS / `.log`) | `leanchecker` (`dt` / RSS / `.lc.log`) | Key Exports |
| --- | --- | ---: | ---: | --- | --- | --- |
| `sieve/src/OddSieveCore.lean` | Handwritten | 1,057 | 49,413 | `1.80s` / `1,432 MB` / `0 B` | `2.2s` / `1,072 MB` / `0 B` | Core sieve predicates, `KeyListTree`, chunk soundness, `mod240_no_coprime_sum` |
| `sieve/src/CovNsCore.lean` | Generated (`W1b`) | 123 | 445,275 | `4.48s` / `1,660 MB` / `0 B` | `1.7s` / `1,087 MB` / `0 B` | `nsSqWitness` (7,240 square witnesses), `oNsOrSq_sound`, `fast_cover_odd_ns_pred` |
| `sieve/src/OddSieve.lean` | Generated (`W7`) | 230 | 13,911 | `1.88s` / `1,797 MB` / `0 B` | `2.6s` / `1,417 MB` / `0 B` | `oddSieve_case1`, `oddSieve_case2`, `oddSieve_b0`–`oddSieve_b5` |
| `analytic/src/SquareParityHelpers.lean` | Handwritten | 389 | 19,664 | `8.07s` / `4,586 MB` / `0 B` | `26.4s` / `3,739 MB` / `0 B` | `two_adic_decomp`, `case1_sq_sq_factor`, `case2_sq_asq_factor`, `dvd_mod8_17/13`, `dvd_mod4_1`, `not_full_four_sq_of_prime_one` |
| `analytic/src/OddCutoff.lean` | Handwritten | 668 | 33,619 | `14.80s` / `4,931 MB` / `0 B` | `26.4s` / `4,081 MB` / `0 B` | `odd_c_weighted_bound`, `odd_c_in_families`, `oddFamilies` (77 families), `oddB` |
| `closure/src/R31Closure.lean` | Handwritten | 216 | 10,972 | `7.77s` / `5,075 MB` / `0 B` | `26.2s` / `4,234 MB` / `0 B` | `no_odd_four_full_sum_50_65`, `jsp000780_all_four_targets`, and 4 target projections |
| **Total** | **4 hand / 2 gen** | **2,683** | **572,854** | **`38.8s` sum / `0 B`** | **`85.5s` sum / `0 B` (6/6 PASS)** | |

### Tier 2: Generated Odd-Sieve Certificate Modules (compiled-only, no `leanchecker`) — 1,496 Modules

Per user preference to skip long blocking per-module `leanchecker` loops on generated sieve files, the remaining `1,496` generated sieve modules (`1,498` generated total minus `CovNsCore` and `OddSieve` in Tier 1) were verified via `lean -DrelaxedAutoImplicit=false`, full transitive `Lean.collectAxioms`, kernel constant-kind inspection, and comment/string-stripped forbidden-token scanning (no `leanchecker` run).

**Sieve parameters (`sieve/meta.json`):** `M=2000003`, `M2=524287`, `M_C1=M_C2=262139`, `TH=400`, `HEX_CHUNK=4096`, `oddB=32792506922539074408`, `XMAX=5726474213`, `RB=[75673, 8001, 1789, 613]`, `SQ_B=[75673, 1789]`, `c_sq=30029`, `c_ns=7189`, `c_ns14=56`, `c_ns138=69`, `o_sq=60097`, `o_ns=93827`, `u_sm1=418`, `u_sm2=497`, `e_case1=1590`, `tot_ns_tuples=131984`, `tot_shifts=407851`, `empty_ra_pairs=159`, `direct_pairs=591`, `direct_ops=92028`, `masked_pairs=1212`, `masked_rows=60233`, `masked_hits=400421`, `true_noncoprime_hits=549`, `case1_coprime_hits_skip5=1`, `bad_tree_entries=380`, `case1_chunk_rows=15`, `covns_square_witnesses=7240`, `total_generated_modules=1498`, `gen_seconds=60.44`.

#### Per-Wave Build Summary (directly aggregated from all 1,499 `sieve/logs/*.time` files)

| Wave | Tier | Modules | Sum Module `real` | Slowest Module | Peak RSS |
| --- | --- | ---: | ---: | --- | --- |
| `OddSieveCore` (handwritten) | core | 1 | `1.8s` | `OddSieveCore: 1.80s` | `1,432 MB` |
| `W0_trees` | light | 127 | `365.4s` | `OSq1: 14.21s` | `2,002 MB @ OSq1` |
| `W1_disp_and_masks` | light | 343 | `1,188.9s` | `BmC_2_0_81: 64.14s` | `5,357 MB @ BmB_1_0_1` |
| `W1b_covns_core` (`CovNsCore`) | light | 1 | `4.5s` | `CovNsCore: 4.48s` | `1,660 MB @ CovNsCore` |
| `W2_cov_shifts_cases` | light | 480 | `6,411.6s` | `Case2: 100.39s` | `6,717 MB @ BSplit_28` |
| `W2b_case1_chunks` | light | 28 | `308.9s` | `Case1C_25: 11.90s` | `2,474 MB @ Case1C_6` |
| `W2c_case1_wrap` (`Case1`) | light | 1 | `1.9s` | `Case1: 1.87s` | `1,377 MB @ Case1` |
| `W3a_direct` | light | 32 | `64.1s` | `Dir_1: 2.26s` | `1,453 MB @ Dir_1` |
| `W3b_masked` | heavy | 410 | `1,333.3s` | `Mp_F_336: 10.57s` | `3,634 MB @ Mp_F_396` |
| `W4a_aok0_cov` | light | 8 | `137.6s` | `AOk_0_1: 37.58s` | `4,458 MB @ AOk_0_1` |
| `W4b_aok1` | light | 3 | `106.9s` | `AOk_1_0: 37.81s` | `4,468 MB @ AOk_1_0` |
| `W4c_aok2` | light | 2 | `68.3s` | `AOk_2_1: 36.67s` | `4,469 MB @ AOk_2_1` |
| `W5a_awrap` | light | 10 | `9.6s` | `AWrap_1_3: 1.11s` | `1,434 MB @ AWrap_1_3` |
| `W5b_sb` | light | 34 | `51.6s` | `SB_2_1_1: 3.70s` | `1,697 MB @ SB_2_1_1` |
| `W6_buckets` | light | 18 | `137.9s` | `Buck_0_3: 11.93s` | `2,955 MB @ Buck_0_3` |
| `W7_master` (`OddSieve`) | light | 1 | `1.9s` | `OddSieve: 1.88s` | `1,797 MB @ OddSieve` |
| **Total Sieve** | | **1,499** | **`10,194.4s`** | `Case2: 100.39s` | **`6,717 MB @ BSplit_28`** |

Selected parallel wall times (16 GiB Mac, `jobs=1..4`): `W3a_direct` `15.9s` (`jobs=4`), `W3b_sm` `288.8s` (`jobs=3`), `W3b_lg` `228.9s` (`jobs=2`), `BSplit` `186.7s` (`jobs=3`), `CovSq` `117.9s` (`jobs=3`), `CovNs_main` `279.4s` (`jobs=2`), `CovNsL_27` `33.8s` (`jobs=1`), `ASh` `281` modules split into 10 batches totaling `2,185.1s` wall (`jobs=1..3`), `W4a_aok0` `107.6s` (`jobs=1`), `W4b_aok1` `106.9s` (`jobs=1`), `W4c_aok2` `68.4s` (`jobs=1`), `W5a_awrap` `9.7s` (`jobs=1`), `W5b_sb_sm` `11.0s` (`jobs=2`, 8 skipped), `W5b_sb_lg` `21.7s` (`jobs=1`), `W6_buckets` `138.7s` (`jobs=1`, initial pass; 4 warning-cleaned modules rebuilt in `24.7s`), `W7_master` `1.9s` (`jobs=1`). Note that `Sum Module real` sums per-module `real` times across parallel workers (`10,225.0s` including analytic and closure).

## Audits (`audit_r31.py` — `PASS in 103.5s`)

1. **Artifact freshness & log audit:** `{'sieve': 1499, 'analytic': 2, 'closure': 1} (total=1502)`, `Missing oleans: 0`, `Stale oleans: 0`, `Non-empty/missing logs: 0`.
2. **Module-name collision audit:** `R31 modules=1502`, `upstream obj modules=1793`, `clashes=0`.
3. **Forbidden-token scan** (comment- and string-stripped regex `\b(sorry|axiom|native_decide|implemented_by|extern|unsafe|admit|partial)\b`): `SCANNED_LEAN_FILES=1502 HITS=0`.
4. **Upstream read-only mtime audit:** All 9 directories matched baseline (`OK`):
   - `r30_parallel_push`: `2026-12-16 13:57:53`
   - `r29_p2_overlap`: `2026-12-16 13:37:29`
   - `r28_parallel_push`: `2026-12-16 13:13:08`
   - `r27_sharp_fiber4`: `2026-12-16 11:55:35`
   - `r24_five_full_closure`: `2026-12-16 02:14:50`
   - `r23_higher_full_bounds`: `2026-12-16 02:07:06`
   - `r21_unconditional_bounds`: `2026-12-16 01:48:07`
   - `r6`: `2026-12-15 22:48:28`
   - `oai_beal_prebuilt`: `2026-12-15 22:47:33`
5. **Kernel constant-kind & transitive axiom audit (`closure/logs/axioms.log`, `76.96s` / `6,417 MB` RSS):**
   - `LOADED_R31_MODULES=1502/1502 R31_CONSTANTS=16983 SUSPICIOUS_DECLS=0` (zero `axiomInfo`, `opaqueInfo`, `quotInfo`, or `isUnsafe` declarations across all 1,502 loaded `r31` modules).
   - `TOTAL_AUDITED_PUB_THMS=85 BAD=0` across `CovNsCore` (2), `OddCutoff` (2), `OddSieve` (8), `OddSieveCore` (57, incl. 8 compiler-generated `KeyListTree.*` / `*.eq_def`), `R31Closure` (6), and `SquareParityHelpers` (10).
   - Every audited theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`, including:
     - `JSP000780.R31Closure.no_odd_four_full_sum_50_65 : [Classical.choice, Quot.sound, propext]`
     - `JSP000780.R31Closure.jsp000780_all_four_targets : [Classical.choice, Quot.sound, propext]`
     - `JSP000780.R31Closure.target_four_full : [Classical.choice, Quot.sound, propext]`
     - `JSP000780.R31Closure.target_higher_powerful : [Classical.choice, Quot.sound, propext]`
     - `JSP000780.R31Closure.erdos939_sums_four_eq_empty : [Classical.choice, Quot.sound, propext]`
     - `JSP000780.R31Closure.not_forall_erdos939_nonempty : [Classical.choice, Quot.sound, propext]`
   - Cross-check confirmed `OddCutoff` and `OddSieveCore` share identical `oddPrimes271`, `oddFamilies` (`oddFamilies_eq := rfl`), `sqfree271` (`sqfree271_eq := rfl`), and `oddB`.

### Caveats

- `leanchecker` was **not** invoked with `--fresh`.
- The `1,496` generated sieve `.olean`s in Tier 2 were **not** individually re-checked with `leanchecker` (only compiled by `lean -DrelaxedAutoImplicit=false`, plus scanned via kernel constant-kind inspection and transitive `Lean.collectAxioms`).
- For external submission (e.g., `TheJustinSunPrize/awards`), `oai_beal_prebuilt` is currently linked as prebuilt `.olean`s from `openai/math` (`d8a83e95f2784780115951f4e26343f0de305676`), and a full `leanchecker --fresh` / independent export check (e.g., on a higher-RAM host) remains optional final hardening.

## Key Engineering Fixes (All Sieve Fixes Synced to `sieve/gen_odd_sieve.py`)

- **`Case1` chunk split:** Split the 418-row `Case1` certificate into `Case1Base` + 28 × 15-row `Case1C_0..27` + thin wrapper `Case1` to eliminate swap spikes.
- **`CovNsCore` non-squarefree square witnesses:** Added `CovNsCore.lean` (`7,240` explicit witnesses in `nsSqWitness`, `oNsOrSq`, `fast_cover_odd_ns_pred`) so `fastOddNS_XY`/`At` never missed non-squarefree squares.
- **`AOrbEq` & `CovSq` syntax:** Rewrote `;`-swallowed `:= by decide;` and wildcard `match` blocks in `AOrbEq.lean` to explicit `rcases hmem with rfl | ... <;> rfl`; split single-line `by_cases ...; · ...; · ...` in `CovSq.lean`.
- **`AOk_2_1` / `AOk_2_2` projection:** Fixed previous-band `(bd-1, bak, ra)` projection (`hp.2` → `hp.2.1`) on `hAFSub_2_*`.
- **`SB_*` dispatch & multi-chunk recursion:** Replaced `rfl` on `c - b` with `rw [hae] at hra; rw [hra] at hm` (159 places) and nested `match rb/rc` with `unfold sbB/sbC; split` (34 files). Replaced backtracking `rcases hc with rfl | ... <;> first | exact hM_...` (76 places across 15 files) — which triggered Lean `isDefEq` unfolding of 2M-bit `allDiffCertsList` masks (`5–6 GB` RSS + `(kernel) deep recursion detected`) — with direct `List.mem_cons.mp` elimination (`SB_0_1_9`: `25.8s` crash → `1.15s`; `SB_2_1_1`: `3.70s`).
- **`Buck_2_2..2_5` unused binders:** Prefixed unused binders in empty-subbucket band-2 theorems with `_` to achieve `0` warnings / `0 B` logs.
- **`OddSieve` `omega` unfolding:** Added `dsimp only [...]` on non-`abbrev` constants and `show a < sieveOddB55` / `show a < sieveOddB62` (12 places) inside `IsABand`.
- **`R31Closure` fixes:** Opened `JSP000780.Assembly` (for `target_full_four_productRep`), removed redundant `; norm_num` in `odd_of_sq_odd`, and added explicit signatures + `rw` equations for the 3 `hsub` quadratic-residue callbacks.
- **`audit_r31.py` fixes:** Prepended Lean toolchain `bin/` to `PATH` for `findSysroot`, switched from unexported `CollectAxioms.collect` to `(collectAxioms n : CoreM _).toIO`, and printed `axioms.time` on non-zero exit.

## Rebuild & Audit Commands

```bash
# 1. Analytic modules (run inside r31_parallel_push/analytic)
./build_r31_analytic.sh

# 2. Odd-sieve certificates (run inside r31_parallel_push/sieve)
#    (Optional: python3 gen_odd_sieve.py to regenerate all 1,498 generated modules)
JOBS_LIGHT=2 JOBS_HEAVY=1 RESUME=1 ./rebuild_odd.sh

# 3. Final closure (run inside r31_parallel_push/closure)
./build_r31_closure.sh

# 4. Full audit (run inside r31_parallel_push)
python3 -u ./audit_r31.py
```
