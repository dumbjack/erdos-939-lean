# JSP-000780 — `r28_parallel_push` (`DEV_COMPILED_PARTIAL`)

Parallel execution of the three viable bypass routes for **JSP-000780** (Erdős Problem #939), strictly isolated under:

```text
<JSP-000780_LOCAL>/r28_parallel_push/
```

No pre-existing sibling directories were modified. `r27_sharp_fiber4/` was imported strictly read-only (`logs/`: 7 files, `2026-12-16 11:53:56–11:55:05 CST`; `obj/`: 3 files, `11:54:02–11:54:15 CST`).

**Honesty status (`DEV_COMPILED_PARTIAL`):** The four original root targets (`Target_JSP000780_FourFull`, `Target_JSP000780_HigherPowerful`, `Erdos939.Erdos939Sums 4 = ∅`, `¬ ∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty`) are **not** yet unconditionally closed. Every `leanchecker` invocation recorded below was run **without** `--fresh`.

## Toolchain & Dependencies

- **Lean:** `4.34.1` (`<LEAN_4_34_1_BIN>`, commit `5045d0056413266e57c625dcd7c365b10e377c52`)
- **Mathlib packages:** `<MATHLIB_PACKAGES>` (rev `d13f23b723b8a846827a245b89c10fc7d3f11612`)
- **Prebuilt Beal library:** `<JSP-000780_LOCAL>/oai_beal_prebuilt/.lake/build/lib/lean` (`openai/math` commit `d8a83e95f2784780115951f4e26343f0de305676`)
- **Read-only local dependencies:** `r6/obj`, `r21_unconditional_bounds/obj`, `r23_higher_full_bounds/obj`, `r23_deg12_sharp_bridge`, `r24_five_full_closure/obj`, `r27_sharp_fiber4/obj`

## Directory Layout & Summary

| Track | Folder | Compiled `.olean` | Compile Warnings | `leanchecker` (no `--fresh`) | Axiom Audit (`BAD=0`) |
| --- | --- | --- | --- | --- | --- |
| Track 1 (Route 2) | `mask50/` (`Mask50` + `Mixed445` + `Mask50Closure`) | `653/653` (`463 + 189 + 1`) | `0` | `Mask50Closure`: PASS (`102s`); per-module loops stopped early at user's request (see below) | `9/9` (`Mask50Closure.axioms.log`, transitive) |
| Track 2a (Route 3) | `route3_d3_and_fees/d3_replay/` | `19/19` | `18` (`4` in 3 D3 mods) | `19/19` PASS (`260s`) | `11/11` (`Axioms.log`) |
| Track 2b (Route 3) | `route3_d3_and_fees/PartialFrameFiberFour.lean` | `1/1` (`16s`) | `0` | PASS (`55s`) | `16/16` (`PartialFrameFiberFour.axioms.log`) |
| Track 3 (Route 4) | `route4_spectral/SquareSymPowerBridge.lean` | `1/1` (`32s`) | `0` | PASS (`211s`) | `29/29` (`SquareSymPowerBridge.axioms.log`) |

All `65/65` audited public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Track 1 (Route 2): `Mask50`, `Mixed445`, and `Mask50Closure`

- **`Mask50` (`4-full < 2^50 = 1,125,899,906,842,624`):** Pure-kernel sieve (`by decide`, `M = 800,119`, `M2 = 65,521`, mod `48`, bounds `B4 = 5792, B5 = 1023, B6 = 322, B7 = 141`).
  - `41,336` 4-full integers `< 2^50` including `1` (`10,734` odd, `30,602` even); `0` collisions mod `800,119` within each odd mod-48 bucket.
  - `waves.json`: `[1, 4, 4, 37, 60, 258, 98, 1]` (`463` modules total): `60` W4 coverage modules, `258` W5 chunk modules (`43` sum + `215` diff, `30,984` certificate rows, `241,307` shortlist hits), `98` W6 wrappers (`32` `ScanS`, `64` `ScanD`, `Mask50EvOK`, `Mask50Cov`), and `Mask50.lean`.
  - Key hand-written files: `src/Mask50Core.lean` (`12,746 B`, `254` lines), `gen_mask50.py` (`21,336 B`), `rebuild_mask50.sh` (`2,187 B`). Note: `gen_mask50.py`'s emitter was synced with the `rcases` glue in `Mask50.lean` without re-running so existing `.olean`s remain valid.
- **`Mixed445` (`4-full + 4-full = odd 5-full ∈ [2^50, 2^51)`):** Pure-kernel reverse-difference sieve (`HI = 2,251,799,813,685,248`, `B4 = 6888, B5 = 1176, B6 = 362, B7 = 156`, reusing `Mask50` and `r24`'s `m51O`).
  - `8,342` 4-full in `[2^50, 2^51)` (`2,126` odd, `6,216` even), `393` odd 5-full, `0` true hits.
  - `98,039` dcov tuples across `58` dcov modules; `rows = {'A': 950, 'B': 950, 'C': 950}` (`2,850` total), `hits = {'A': 4004, 'B': 838, 'C': 812}` (`5,654` total).
  - `waves_mixed445.json`: `[1, 8, 18, 87, 74, 1]` (`189` modules total). Generated in `1.45s`; compiled `189/189` on first run in `403s` (`W0 3s, W1 24s, W2 55s, W3 255s, W4 60s, W5 6s`).
  - Key hand-written files: `src/Mixed445Core.lean` (`11,540 B`, `220` lines), `gen_mixed445.py` (`23,149 B`).
- **`Mask50Closure.lean` (`8,221 B`, `164` lines):** Integrates `Mask50`, `Mixed445`, `FiveFullClosure`, `SharpFiberFourBounds`, and `FinalAssembly`. Compiled in `20s` (`0` warnings), `leanchecker Mask50Closure` PASS in `102s` (no `--fresh`), `TOTAL_THEOREMS=9 BAD=0`:
  - `no_four_full_sum_below_50`, `four_full_c_ge_pow50`, `four_full_c_in_window50_74`, `not_two_pow_seven_dvd_c`, `even_c_val2_4_5_6_bands`, `no_coprime_446`, `no_coprime_445`, `even_c_only_4_5_6`, `all_four_targets_of_window50_shrunk`.
- **Per-module `leanchecker` status for `Mask50` & `Mixed445` (stopped early):**
  - At the user's request, the two `xargs -P 4` per-module `leanchecker` loops were terminated before completion. Because shell redirection creates each `.lc.log` before `leanchecker` starts, up to `4` files per job were still in-flight at termination:
    - `Mask50`: `414/463` `.lc.log` created (`0` nonempty) — `W0–W5` all `364/364` completed (`W0:1/1, W1:4/4, W2:4/4, W3:37/37, W4:60/60, W5:258/258`), `W6: 50/98`, `W7: 0/1` (so at least `410/463` finished cleanly).
    - `Mixed445`: `189/189` `.lc.log` created (`0` nonempty) — `W0:1/1, W1:8/8, W2:18/18, W3:87/87, W4:74/74, W5:1/1`, terminated while the final batch was still running (so at least `185/189` finished cleanly; `PASS` line not yet printed).
  - Standalone `Mask50.axioms.log` and `Mixed445.axioms.log` were not generated because those trailing `#print axioms` steps followed the stopped loops; `Mask50Closure.axioms.log` already ran `Lean.collectAxioms` transitively across both modules with `BAD=0`. All `653/653` modules compiled through `lean -DrelaxedAutoImplicit=false` with `0` warnings and `0` nonempty compile logs.
  - To finish the remaining per-module `leanchecker` checks later (re-checking only modules without a `.lc.log` plus the final batch from each run), run with `LEAN_PATH="$PWD/obj:$BASE/r24_five_full_closure/obj:$BASE/r6/obj:$MP"` (or run `leanchecker --fresh Mask50Closure` on a single full-replay pass).

## Track 2 (Route 3): `D3_PoleTransfer_R6` Replay & `PartialFrameFiberFour.lean`

- **`d3_replay/` (`D3_PoleTransfer_R6`):** Unpacked `JSP780_Final_Assembly_R4.zip` (`545,916 B`) plus the 3 modules from `r25_work/inbox/d3_r6/JSP780_D3_PoleTransfer_R5/`.
  - `19/19` modules compiled (`~35s`), `19/19` `leanchecker` PASS (`260s`, no `--fresh`, all 19 `.lc.log` are `0 B`).
  - Axiom audit (`TOTAL_THEOREMS=11 BAD=0`):
    - `ActualWittClosure` (3): `theta_reverse_neighbor_contact_norm`, `theta_forward_contact_norm`, `actual_upper_kernel_step`.
    - `ActualPoleTransfer` (3): `dvd_iff_norm_le_of_valuation`, `actual_pair_ideal_iff_dvd`, `actual_reverse_neighbor_transfer_iff`.
    - `ActualPoleTransferIterated` (2): `actual_reverse_iterated_transfer_iff`, `actual_reverse_iterated_contact_norm`.
    - `ActualHigherPoleTransfer` (3): `pow_add_mem_of_powers`, `actual_higher_order_pole_transfer`, `tilt_dvd_of_untilt_dvd`.
  - Compile warnings (counted strictly by `: warning:` diagnostics in `d3_replay/logs/*.log`): **`18`** total — `ActualThickening: 10`, `MathlibFontaineKernel: 3`, `ActualHigherPoleTransfer: 2`, `ActualPoleTransfer: 1`, `ActualPoleTransferIterated: 1`, `ActualWitt: 1` (`4` across the 3 D3 modules; `0` in `ActualWittClosure`). Note: `replay_d3.sh` (`5,433 B`) uses `grep -c 'warning:'`, which overcounts `ActualHigherPoleTransfer` by `1` due to a `Hint:` line containing `to silence this warning:`; also on macOS case-insensitive APFS, `axioms.log` overwrites `Axioms.log`. `replay_d3.sh` was updated after the run to include the Python comment-stripping scanner and was not re-run.
- **`PartialFrameFiberFour.lean` (`57,704 B`, `937` lines):** Compiled `lean -DrelaxedAutoImplicit=false` in `16s` (`0` warnings), `leanchecker` PASS in `55s` (no `--fresh`), `TOTAL_THEOREMS=16 BAD=0`:
  - `two_len_add_four_theta_qStar_lt`, `heavy_line_coeffs_qStar`, `frame_bounded_admissible_bound_qStar`, `frame_bounded_global_square_qStar`, `sharp_square_master_L`, `L2_sum_ineq`, `L2_diff_ratio_lt`, `even_c_impossible_of_L2`, `odd_c_lt_pow53_of_L2`, `even_a_lt_pow50_of_L2_ratio_7_10`, `even_a_lt_pow45_of_L2_ratio_4_5`, `even_a_impossible_of_L2_ratio_9_10`, `odd_c_lt_pow42_of_L2_half_loss`, `shape_square_inactive_two_cap`, `shape_square_inactive_two_le_neg_one`, `all_four_targets_of_L2_and_odd_window53`.

## Track 3 (Route 4): `SquareSymPowerBridge.lean` & `ROUTE4_GAP_AUDIT.md`

- **`SquareSymPowerBridge.lean` (`36,691 B`, `662` lines):** Instantiates `JSP780.R22.unconditional_r19_global_height_inequality` on the splitting field of `(X^2 - a)(X^2 - b)(X^2 + 1)` (degree `≤ 8`, elementary abelian 2-group, totally complex, wild ramification only at `p = 2`), using `VExact.intCast` instead of `norm_algebraMap'` on `PadicAlgCl p`.
  - Compiled `lean -DrelaxedAutoImplicit=false` in `32s` (`0` warnings, `0` errors; `logs/SquareSymPowerBridge.log` is `1,834 B` containing 17 inline `#print axioms` outputs), `leanchecker` PASS in `211s` (no `--fresh`), `TOTAL_THEOREMS=29 BAD=0`.
  - Minor doc note: line 35 mentions `VExact.natCast` while the actual proof at line 421 calls `VExact.intCast` (left untouched to preserve the verified `.olean`).
- **`ROUTE4_GAP_AUDIT.md` (`7,254 B`):** Full analysis of `SquareField` vs. `Fiber.four` orbit sizes, `r19`/`r22` interface gap, and quantitative thresholds.

## Forbidden-Token Scan

Comment- and string-stripped scan for `\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|csimp|lcProof)\b` across all **`686`** `.lean` files under `r28_parallel_push/`:
- **`674` compiled/new files** (`655` new/generated + `19` compiled D3 replay modules): **`0` hits**.
- **`12` unused upstream `.lean` files** unpacked in `route3_d3_and_fees/d3_replay/src/`: **`1` hit** at `route3_d3_and_fees/d3_replay/src/FormalConjecturesForMathlib/Data/Nat/Full.lean:91` (`unsafe` inside `Q(ℕ)` metaprogramming `let outAsList : List Q(ℕ) := (unsafe n.primeFactors.val.unquot).map mkNatLit`).

## Exact Remaining Gap (`qStar = 8/3`)

| Regime (`frameLog`) | Inactive `p = 2` loss | Even `c` surviving | Odd `c` surviving |
| --- | --- | --- | --- |
| `log 4` (current unconditional, `r27` + `Mask50` + `Mixed445`) | `-1` | `v_2(c) = 4`: `[2^50, 2^62)`; `v_2(c) = 5`: `[2^50, 2^57)`; `v_2(c) = 6`: `[2^50, 2^53)` (`2^7 ∣ c` eliminated) | `[2^50, 2^74)` with `¬ Full 5 c` and `r27` ratio/2-adic cuts |
| `log 2` (`L = 2`) | `-1` | Empty (`< 2^41`) | `[2^50, 2^53)` with even summand `10 a < 7 c` |
| `log 2` (`L = 2`) | `-1/2` (if inactive cap bypassed) | Empty (`< 2^41`) | Empty (`< 2^42`) |
| `0` (`L = 1`, `r26`) | `-1` | Empty (`< 2^31`) | Empty (`< 2^31`) |
