# `r27_sharp_fiber4`: Unconditional Sharp `Shape.square` (`Fiber.four`) Bounds for JSP-000780

Self-contained, 100% unconditional Lean 4.34.1 formalization tightening the live finite window `2 ^ 42 ≤ c < 2 ^ 74` for coprime `4`-full triples `a + b = c` (`a, b > 0`, `a.Coprime b`, `Full 4 a`, `Full 4 b`, `Full 4 c`).

## Why `Fiber.four` Gave `2 ^ 74` and What `r27` Recovers

Upstream `OAI.NumberTheory.Beal.Cyclic.Fiber.four` fixes `q = 21 / 8`, floors every odd prime exponent at `m_p = 4` (`j = 0.54638`), bounds `log (√a + √b) ≤ (log c + log 2) / 2`, and subtracts `totalLoss = log 2` unconditionally at `p = 2`.

`r27_sharp_fiber4` invokes `Cyclic.global_of_spectral Spectral.inequality Cyclic.localBridge` directly on `Shape.square` at `qStar = 8 / 3` for any signed coprime relation `X - Y = T` (`X, Y ∈ ℤ`, `T ∈ ℕ⁺`), recovering three exact losses:

1. **Active `p = 2` gain (`twoGain`)**: whenever `2 ^ m ‖ T` (`m ≥ 4`), `JExact.peel_sq_one` (`w = 1`) splits the two square roots `±r` of `X / Y = 1 + T / Y` so `r - 1` and `-r - (-1)` each carry `JExact _ (m - 1) (m - 2)` (with `m - 1 - wild 2 = m - 2 ≥ 2 > 1 = vd 2` for all `m ≥ 4`). The short slot (`ε true = 1`, depth `m - 3`) uses `Shape.Local.light` at `m = 4` and `Shape.Local.active` for `m ≥ 5`; the long slot (`ε false = -1`, depth `m - 2`) uses `Shape.Local.active` for all `m ≥ 4`.
2. **Per-prime exponent rates (`oddRate`)**: keeps the exact rate at every odd prime `p ∣ T` (`m_p = 4 → ≥ 0.54642`, `5 → ≥ 0.56726`, `6 → ≥ 0.57847`, `7 → ≥ 0.58520`, `8 → ≥ 0.58955`).
3. **Exact Archimedean term & orientation swapping**: retains `log (√|X| + √|Y|)` and instantiates both `T = c, X = a, Y = -b` (`a + b = c`) and `T = a, X = c, Y = b` (`c - b = a`, used when `c` is odd and `2 ∣ a`).

## Files

- `src/SharpFiberFourCore.lean`: `sharp_square_master`, `sharp_sum_master`, `sharp_diff_master`, `oddRate`, `twoGain`, and monotonicity/scaling lemmas (depends only on `OAI` + `Mathlib`).
- `src/SharpFiberFourNumeric.lean`: `beal_num`-certified constants at `qStar = 8 / 3` and the uniform `m ≥ 12` linear lower bound `0.59350 * m - 0.06075 ≤ twoGain qStar m`.
- `src/SharpFiberFourBounds.lean`: unconditional stratified cutoffs, exclusions, and reduction of all four original root targets (links `r6/obj` and `r21_unconditional_bounds/obj`).
- `rebuild.sh`: clean rebuild (`lean -DrelaxedAutoImplicit=false`), forbidden-token scan, `leanchecker`, and exhaustive axiom audit.

## Headline Unconditional Results

### Even `c` (`2 ∣ c`) — `even_c_stratified_lt`, `even_c_lt_pow62`, `not_two_pow_twelve_dvd_c`

| `v_2(c)` | Unconditional upper bound | Odd part `c / 2 ^ v_2(c)` | Status with `Mask42` (`2 ^ 42 ≤ c`) |
|---|---|---|---|
| `4` | `c < 2 ^ 62` | `< 2 ^ 58` | Open (12-bit drop from `2 ^ 74`) |
| `5` | `c < 2 ^ 57` | `< 2 ^ 52` | Open |
| `6` | `c < 2 ^ 53` | `< 2 ^ 47` | Open |
| `7` | `c < 2 ^ 50` | `< 2 ^ 43` | Open (closed if `Mask50` lands) |
| `8` | `c < 2 ^ 48` | `< 2 ^ 40` | Open (closed if `Mask50` lands) |
| `9` | `c < 2 ^ 46` | `< 2 ^ 37` | Open (closed if `Mask50` lands) |
| `10` | `c < 2 ^ 45` | `< 2 ^ 35` | Open (closed if `Mask50` lands) |
| `11` | `c < 2 ^ 43` | `< 2 ^ 32` | Open (closed if `Mask50` lands) |
| `≥ 12` | `c < 2 ^ 42` | — | **Eliminated** (`¬ 2 ^ 12 ∣ c`) |

Also proved:
- `even_c_lt_pow59_of_ratio_10` (`9 * a ≤ b → c < 2 ^ 59`), `even_c_lt_pow54_of_ratio_100` (`99 * a ≤ b → c < 2 ^ 54`).
- `not_even_c_of_full5_c`: for mixed `(4, 4, 5)` (`Full 4 a, Full 4 b, Full 5 c`), **`¬ (2 ∣ c)`** (closes the entire even-`c` half of `(4, 4, 5)` and `(4, 4, 6)`), plus `full5_c_odd_and_lt_pow51` and `full6_c_odd_and_lt_pow44`.
- `even_c_only_4_5_6_of_window50`: given any `c < 2 ^ 50` exclusion, only `v_2(c) ∈ {4, 5, 6}` survive for even `c`.

### Odd `c` (`2 ∤ c`, unique even summand placed first: `2 ∣ a`)

- `odd_c_lt_pow71_of_small_a_10` (`a ≤ c/10 → c < 2 ^ 71`), `odd_c_lt_pow66_of_small_a_100` (`a ≤ c/100 → c < 2 ^ 66`).
- Swapped `T = a, X = c, Y = b`: `a ≥ 0.7 c → c < 2 ^ 71`, `0.75 c → 2 ^ 69`, `0.8 c → 2 ^ 67`, `0.9 c → 2 ^ 62`, `0.95 c → 2 ^ 59`, `0.99 c → 2 ^ 55`.
- Combined with `v_2(a)` when `b ≤ a`: `2 ^ 6 ∣ a → c < 2 ^ 71`, `2 ^ 8 ∣ a → c < 2 ^ 66`, `2 ^ 12 ∣ a → c < 2 ^ 59`, `¬ (2 ^ 29 ∣ a)`; `4 * b ≤ a → ¬ (2 ^ 16 ∣ a)`; `9 * b ≤ a → ¬ (2 ^ 12 ∣ a)`.

### Master Weighted Inequality & Target Reduction

- `per_prime_sum_ineq`, `per_prime_diff_ineq`: certified `m_p = 4, 5, 6, ≥ 7` inequalities using `oddLogPartEq` / `oddLogPartGe`.
- `all_four_targets_of_shrunk_window`: reduces all four original root targets to `EvenCRemaining ∧ OddCRemaining`.

## Build & Verification

```bash
./rebuild.sh
```

Note: `leanchecker` checks each built module individually (without `--fresh`, since `SharpFiberFourBounds` imports `r6`'s large `Mask42` finite certificate).
