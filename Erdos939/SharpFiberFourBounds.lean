module
public import Erdos939.SharpFiberFourCore
public import Erdos939.SharpFiberFourNumeric
public import Erdos939.FinalAssembly
public import Erdos939.FourFullEffectiveBound

@[expose] public section

/-!
# Unconditional Shrunk-Window Bounds for JSP-000780 (`r27_sharp_fiber4`)

All theorems in this file are 100% unconditional and depend strictly on standard axioms
`[propext, Classical.choice, Quot.sound]`.

## Headline Unconditional Results (`a + b = c`, `a, b > 0`, `a.Coprime b`, `Full 4 a, b, c`)
1. `even_c_lt_pow62`: `2 ∣ c → c < 2 ^ 62` (12-bit drop from `2 ^ 74`).
2. `even_c_stratified_lt`:
   - `v_2(c) = 4 → c < 2 ^ 62`
   - `v_2(c) = 5 → c < 2 ^ 57`
   - `v_2(c) = 6 → c < 2 ^ 53`
   - `v_2(c) = 7 → c < 2 ^ 50`
   - `v_2(c) = 8 → c < 2 ^ 48`
   - `v_2(c) = 9 → c < 2 ^ 46`
   - `v_2(c) = 10 → c < 2 ^ 45`
   - `v_2(c) = 11 → c < 2 ^ 43`
   - `12 ≤ v_2(c) → c < 2 ^ 42`
3. `not_two_pow_twelve_dvd_c`: `¬ (2 ^ 12 ∣ c)` (via `Mask42`).
4. `even_c_odd_part_lt_pow58`: `2 ∣ c → c / 2 ^ (c.factorization 2) < 2 ^ 58`.
5. `not_even_c_of_full5_c`: for mixed `(4, 4, 5)` (`Full 4 a, Full 4 b, Full 5 c`), `¬ (2 ∣ c)`
   (closes the entire even-`c` half of `(4, 4, 5)` unconditionally).
6. `odd_c_even_a_unbalanced_*` and `odd_c_even_a_not_pow*`: applying the `T = a, X = c, Y = b`
   orientation when `2 ∣ a` (so `c` is odd), proving sharper bounds whenever `a / c ≥ 0.7`
   or `v_2(a)` is large, including `b ≤ a → ¬ (2 ^ 29 ∣ a)` and `9 * b ≤ a → ¬ (2 ^ 12 ∣ a)`.
7. `per_prime_sum_ineq` and `per_prime_diff_ineq`: exact certified `m_p = 4, 5, 6, ≥ 7`
   weighted logarithmic master inequalities.
8. `all_four_targets_of_shrunk_window` and `even_c_only_4_5_6_of_window50`: exact reduction
   of all four original JSP-000780 / Erdős #939 root targets to the narrowed window.
-/

open scoped Classical BigOperators
noncomputable section

namespace JSP000780.SharpFiberFour

open Real OAI.NumberTheory.Beal.Cyclic JSP000780.Targets JSP000780.Assembly JSP000780.UnconditionalBounds

/-! ### Helper to convert `k * log 2` inequalities to `c < 2 ^ k` -/

private lemma nat_lt_two_pow_of_log_lt {c k : ℕ} (hc : 0 < c)
    (h : Real.log (c : ℝ) < (k : ℝ) * Real.log 2) : c < 2 ^ k := by
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  have h2_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hlog : Real.log (c : ℝ) < Real.log ((2 ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact h
  exact_mod_cast (Real.log_lt_log_iff hc_pos h2_pos).mp hlog

private lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private lemma budget_max_le : max (0 : ℝ) (Real.log 4 + budget qStar) ≤ 0.63496 :=
  max_le (by norm_num) budget_qStar_le

private lemma odd_sum_decomp_ge {T : ℕ} (hT : 0 < T) (fT : Full 4 T) :
    (0.54642 : ℝ) * Real.log (T : ℝ)
      + 0.02084 * oddLogPartEq T 5
      + 0.03205 * oddLogPartEq T 6
      + 0.03878 * oddLogPartGe T 7
      - 0.54642 * (T.factorization 2 : ℝ) * Real.log 2
      ≤ ∑ p ∈ T.primeFactors.erase 2,
          oddRate qStar (T.factorization p) * (T.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hsum : ∑ p ∈ T.primeFactors.erase 2,
      ((0.54642 : ℝ) + (if T.factorization p = 5 then 0.02084 else 0) +
        (if T.factorization p = 6 then 0.03205 else 0) +
        (if 7 ≤ T.factorization p then 0.03878 else 0)) *
        ((T.factorization p : ℝ) * Real.log (p : ℝ))
      ≤ ∑ p ∈ T.primeFactors.erase 2,
          oddRate qStar (T.factorization p) * (T.factorization p : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hdvd : p ∣ T := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hm4 : 4 ≤ T.factorization p := fT p hprime hdvd
    have hnn : 0 ≤ (T.factorization p : ℝ) * Real.log (p : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_le))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (oddRate_ge_decomp hm4) hnn
  have hexpand : ∑ p ∈ T.primeFactors.erase 2,
      ((0.54642 : ℝ) + (if T.factorization p = 5 then 0.02084 else 0) +
        (if T.factorization p = 6 then 0.03205 else 0) +
        (if 7 ≤ T.factorization p then 0.03878 else 0)) *
        ((T.factorization p : ℝ) * Real.log (p : ℝ))
      = (0.54642 : ℝ) * (∑ p ∈ T.primeFactors.erase 2, (T.factorization p : ℝ) * Real.log (p : ℝ))
        + 0.02084 * oddLogPartEq T 5
        + 0.03205 * oddLogPartEq T 6
        + 0.03878 * oddLogPartGe T 7 := by
    unfold oddLogPartEq oddLogPartGe
    simp only [Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, zero_mul, mul_zero]
  rw [hexpand, sum_odd_primeFactors_log hT] at hsum
  linarith

/-! ### Certified per-prime weighted master inequalities -/

/-- Certified per-prime weighted inequality for `a + b = c` (`T = c, X = a, Y = -b`). -/
theorem per_prime_sum_ineq {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) :
    (0.54642 : ℝ) * Real.log (c : ℝ)
      + 0.02084 * oddLogPartEq c 5
      + 0.03205 * oddLogPartEq c 6
      + 0.03878 * oddLogPartGe c 7
      + (twoGain qStar (c.factorization 2) - 0.54642 * (c.factorization 2 : ℝ)) * Real.log 2
      ≤ Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) + Real.log 2 + 0.63496 := by
  have hc42 := (four_full_c_in_window74 ha hb he hab fa fb fc).1
  have hm := sharp_sum_master one_lt_qStar ha hb he hab fa fb fc hc42
  have hd := odd_sum_decomp_ge (show 0 < c by omega) fc
  linarith [budget_max_le]

/-- Certified per-prime weighted inequality for `c - b = a` (`T = a, X = c, Y = b`). -/
theorem per_prime_diff_ineq {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) :
    (0.54642 : ℝ) * Real.log (a : ℝ)
      + 0.02084 * oddLogPartEq a 5
      + 0.03205 * oddLogPartEq a 6
      + 0.03878 * oddLogPartGe a 7
      + (twoGain qStar (a.factorization 2) - 0.54642 * (a.factorization 2 : ℝ)) * Real.log 2
      ≤ Real.log (Real.sqrt (c : ℝ) + Real.sqrt (b : ℝ)) + Real.log 2 + 0.63496 := by
  have hc42 := (four_full_c_in_window74 ha hb he hab fa fb fc).1
  have hm := sharp_diff_master one_lt_qStar ha hb he hab fa fb fc hc42
  have hd := odd_sum_decomp_ge ha fa
  linarith [budget_max_le]

private lemma sum_core_ineq {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) :
    (0.04642 : ℝ) * Real.log (c : ℝ)
      + (twoGain qStar (c.factorization 2) - 0.54642 * (c.factorization 2 : ℝ)) * Real.log 2
      ≤ (3 / 2 : ℝ) * Real.log 2 + 0.63496 := by
  have hp := per_prime_sum_ineq ha hb he hab fa fb fc
  have hnn5 := oddLogPartEq_nonneg c 5
  have hnn6 := oddLogPartEq_nonneg c 6
  have hnn7 := oddLogPartGe_nonneg c 7
  have harch : Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) ≤
      Real.log (c : ℝ) / 2 + Real.log 2 / 2 := by
    have hsq : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≤ Real.sqrt (2 * (c : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hc_eq : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast he
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        Real.sq_sqrt (Nat.cast_nonneg b : (0 : ℝ) ≤ b),
        sq_nonneg (Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ))]
    calc Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))
        ≤ Real.log (Real.sqrt (2 * (c : ℝ))) :=
          Real.log_le_log (by positivity) hsq
      _ = Real.log (c : ℝ) / 2 + Real.log 2 / 2 := by
          rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by exact_mod_cast (show c ≠ 0 by omega))]
          ring
  linarith

/-! ### Even-`c` stratified unconditional bounds (`2^74 → 2^62`, `v_2(c) ≥ 12` eliminated) -/

/-- Exact unconditional upper-exponent table for `c` when `2 ^ m ‖ c` (`m = c.factorization 2`). -/
def evenCMaxPow : ℕ → ℕ
  | 4 => 62
  | 5 => 57
  | 6 => 53
  | 7 => 50
  | 8 => 48
  | 9 => 46
  | 10 => 45
  | 11 => 43
  | _ => 42

private lemma even_c_lt_of_excess {a b c k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c)
    (e : ℝ) (he_ge : e ≤ twoGain qStar (c.factorization 2) - 0.54642 * (c.factorization 2 : ℝ))
    (hnum : (3 / 2 - e : ℝ) * Real.log 2 + 0.63496 < 0.04642 * (k : ℝ) * Real.log 2) :
    c < 2 ^ k := by
  have hcore := sum_core_ineq ha hb he hab fa fb fc
  have hl2 := log_two_pos
  apply nat_lt_two_pow_of_log_lt (by omega)
  nlinarith

theorem even_c_stratified_lt {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c)
    (h2 : 2 ∣ c) :
    c < 2 ^ evenCMaxPow (c.factorization 2) := by
  have hm4 : 4 ≤ c.factorization 2 := fc 2 Nat.prime_two h2
  rcases Nat.lt_or_ge (c.factorization 2) 12 with hlt | hge
  · interval_cases hm : c.factorization 2
    · apply even_c_lt_of_excess ha hb he hab fa fb fc (1.72704 - 0.54642 * 4)
        (by rw [hm]; norm_num; linarith [twoGain_4_ge])
        (by unfold evenCMaxPow; push_cast; linarith [Real.log_two_gt_d9])
    · apply even_c_lt_of_excess ha hb he hab fa fb fc (2.52741 - 0.54642 * 5)
        (by rw [hm]; norm_num; linarith [twoGain_5_ge])
        (by unfold evenCMaxPow; push_cast; linarith [Real.log_two_gt_d9])
    · apply even_c_lt_of_excess ha hb he hab fa fb fc (3.26225 - 0.54642 * 6)
        (by rw [hm]; norm_num; linarith [twoGain_6_ge])
        (by unfold evenCMaxPow; push_cast; linarith [Real.log_two_gt_d9])
    · apply even_c_lt_of_excess ha hb he hab fa fb fc (3.93103 - 0.54642 * 7)
        (by rw [hm]; norm_num; linarith [twoGain_7_ge])
        (by unfold evenCMaxPow; push_cast; linarith [Real.log_two_gt_d9])
    · apply even_c_lt_of_excess ha hb he hab fa fb fc (4.57429 - 0.54642 * 8)
        (by rw [hm]; norm_num; linarith [twoGain_8_ge])
        (by unfold evenCMaxPow; push_cast; linarith [Real.log_two_gt_d9])
    · apply even_c_lt_of_excess ha hb he hab fa fb fc (5.20474 - 0.54642 * 9)
        (by rw [hm]; norm_num; linarith [twoGain_9_ge])
        (by unfold evenCMaxPow; push_cast; linarith [Real.log_two_gt_d9])
    · apply even_c_lt_of_excess ha hb he hab fa fb fc (5.82778 - 0.54642 * 10)
        (by rw [hm]; norm_num; linarith [twoGain_10_ge])
        (by unfold evenCMaxPow; push_cast; linarith [Real.log_two_gt_d9])
    · apply even_c_lt_of_excess ha hb he hab fa fb fc (6.44613 - 0.54642 * 11)
        (by rw [hm]; norm_num; linarith [twoGain_11_ge])
        (by unfold evenCMaxPow; push_cast; linarith [Real.log_two_gt_d9])
  · set m := c.factorization 2
    have hpow : evenCMaxPow m = 42 := by
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | rfl
    rw [hpow]
    have h12 := twoGain_ge_linear_12 hge
    have hm_r : (12 : ℝ) ≤ m := by exact_mod_cast hge
    apply even_c_lt_of_excess ha hb he hab fa fb fc (0.59350 * 12 - 0.06075 - 0.54642 * 12)
      (by linarith)
      (by push_cast; linarith [Real.log_two_gt_d9])

/-- **12-bit unconditional reduction for even `c`:** every coprime `Full 4` sum `a + b = c`
with `2 ∣ c` satisfies `c < 2 ^ 62` (down from `2 ^ 74`). -/
theorem even_c_lt_pow62 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2 : 2 ∣ c) :
    c < 2 ^ 62 := by
  have hm4 : 4 ≤ c.factorization 2 := fc 2 Nat.prime_two h2
  exact even_c_lt_of_excess ha hb he hab fa fb fc (1.72704 - 0.54642 * 4)
    (twoGain_ge_of_four_le hm4)
    (by push_cast; linarith [Real.log_two_gt_d9])

/-- **Complete unconditional elimination of `2 ^ 12 ∣ c`** (combining `even_c_stratified_lt`
with `Mask42`'s `2 ^ 42 ≤ c`). -/
theorem not_two_pow_twelve_dvd_c {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) :
    ¬ (2 ^ 12 ∣ c) := by
  intro hd12
  have hc42 := (four_full_c_in_window74 ha hb he hab fa fb fc).1
  have h2 : 2 ∣ c := dvd_trans (dvd_pow_self 2 (by decide)) hd12
  have hm12 : 12 ≤ c.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd12
  have hlt := even_c_stratified_lt ha hb he hab fa fb fc h2
  have hpow : evenCMaxPow (c.factorization 2) = 42 := by
    generalize c.factorization 2 = m at hm12
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | rfl
  rw [hpow] at hlt
  omega

/-- Every even `c` in a coprime `Full 4` sum has `4 ≤ v_2(c) ≤ 11`. -/
theorem even_c_val2_range {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2 : 2 ∣ c) :
    4 ≤ c.factorization 2 ∧ c.factorization 2 ≤ 11 := by
  refine ⟨fc 2 Nat.prime_two h2, ?_⟩
  by_contra hgt
  push Not at hgt
  have hd12 : 2 ^ 12 ∣ c :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hgt
  exact not_two_pow_twelve_dvd_c ha hb he hab fa fb fc hd12

/-- For every even `c`, its odd part satisfies `c / 2 ^ v_2(c) < 2 ^ (evenCMaxPow (v_2 c) - v_2 c)`. -/
theorem even_c_odd_part_stratified_lt {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2 : 2 ∣ c) :
    c / 2 ^ (c.factorization 2) < 2 ^ (evenCMaxPow (c.factorization 2) - c.factorization 2) := by
  have hlt := even_c_stratified_lt ha hb he hab fa fb fc h2
  have hrng := even_c_val2_range ha hb he hab fa fb fc h2
  have hle : c.factorization 2 ≤ evenCMaxPow (c.factorization 2) := by
    have ⟨h1, h2'⟩ := hrng
    generalize c.factorization 2 = m at h1 h2'
    interval_cases m <;> decide
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hle]
  exact hlt

/-- Every even `c` has odd part strictly below `2 ^ 58`. -/
theorem even_c_odd_part_lt_pow58 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2 : 2 ∣ c) :
    c / 2 ^ (c.factorization 2) < 2 ^ 58 := by
  have hlt := even_c_odd_part_stratified_lt ha hb he hab fa fb fc h2
  have ⟨h1, h2'⟩ := even_c_val2_range ha hb he hab fa fb fc h2
  have hle : evenCMaxPow (c.factorization 2) - c.factorization 2 ≤ 58 := by
    generalize c.factorization 2 = m at h1 h2'
    interval_cases m <;> decide
  exact hlt.trans_le (Nat.pow_le_pow_right (by decide) hle)

/-- Every even `c` with `2 ^ 7 ∣ c` lies strictly below `2 ^ 50` (killed immediately by `Mask50`). -/
theorem even_c_lt_pow50_of_pow7_dvd {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hd7 : 2 ^ 7 ∣ c) :
    c < 2 ^ 50 := by
  have hm7 : 7 ≤ c.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd7
  exact even_c_lt_of_excess ha hb he hab fa fb fc (3.93103 - 0.54642 * 7)
    (twoGain_ge_of_seven_le hm7)
    (by push_cast; linarith [Real.log_two_gt_d9])

/-! ### Complete unconditional elimination of even-`c` mixed `(4, 4, 5)` and `(4, 4, 6)` -/

/-- **Even-`c` half of mixed `(4, 4, 5)` is completely impossible** (`log2 c < 40.52 < 42`). -/
theorem not_even_c_of_full5_c {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc5 : Full 5 c) :
    ¬ (2 ∣ c) := by
  intro h2
  have fc4 : Full 4 c := fun p hp hd => (fc5 p hp hd).trans' (by decide)
  have hc42 := (four_full_c_in_window74 ha hb he hab fa fb fc4).1
  have hm := sharp_sum_master one_lt_qStar ha hb he hab fa fb fc4 hc42
  have hodd : (0.56726 : ℝ) * (Real.log (c : ℝ) - (c.factorization 2 : ℝ) * Real.log 2)
      ≤ ∑ p ∈ c.primeFactors.erase 2,
          oddRate qStar (c.factorization p) * (c.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [← sum_odd_primeFactors_log (by omega), Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hdvd := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hm5 : 5 ≤ c.factorization p := fc5 p hprime hdvd
    have hnn : 0 ≤ (c.factorization p : ℝ) * Real.log (p : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_le))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (oddRate_5_ge.trans (oddRate_mono one_lt_qStar (by decide) hm5)) hnn
  have harch : Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) ≤
      Real.log (c : ℝ) / 2 + Real.log 2 / 2 := by
    have hsq : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≤ Real.sqrt (2 * (c : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hc_eq : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast he
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        Real.sq_sqrt (Nat.cast_nonneg b : (0 : ℝ) ≤ b),
        sq_nonneg (Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ))]
    calc Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))
        ≤ Real.log (Real.sqrt (2 * (c : ℝ))) := Real.log_le_log (by positivity) hsq
      _ = Real.log (c : ℝ) / 2 + Real.log 2 / 2 := by
          rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by exact_mod_cast (show c ≠ 0 by omega))]
          ring
  have hm5 : 5 ≤ c.factorization 2 := fc5 2 Nat.prime_two h2
  have hex := twoGain_ge_of_five_le_rate5 hm5
  have hl2 := log_two_pos
  have hbud := budget_max_le
  have hlt : c < 2 ^ 42 := nat_lt_two_pow_of_log_lt (by omega) (by
    push_cast
    nlinarith [Real.log_two_gt_d9])
  omega

/-- Every coprime mixed `(4, 4, 5)` triple has `c < 2 ^ 51` (and `c` is odd). -/
theorem full5_c_odd_and_lt_pow51 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc5 : Full 5 c) :
    ¬ (2 ∣ c) ∧ c < 2 ^ 51 := by
  have hodd2 := not_even_c_of_full5_c ha hb he hab fa fb fc5
  refine ⟨hodd2, ?_⟩
  have fc4 : Full 4 c := fun p hp hd => (fc5 p hp hd).trans' (by decide)
  have hc42 := (four_full_c_in_window74 ha hb he hab fa fb fc4).1
  have hm := sharp_sum_master one_lt_qStar ha hb he hab fa fb fc4 hc42
  have hv0 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hodd2
  have hodd : (0.56726 : ℝ) * Real.log (c : ℝ)
      ≤ ∑ p ∈ c.primeFactors.erase 2,
          oddRate qStar (c.factorization p) * (c.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hs := sum_odd_primeFactors_log (show 0 < c by omega)
    rw [hv0, Nat.cast_zero, zero_mul, sub_zero] at hs
    rw [← hs, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hdvd := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hnn : 0 ≤ (c.factorization p : ℝ) * Real.log (p : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_le))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (oddRate_5_ge.trans (oddRate_mono one_lt_qStar (by decide) (fc5 p hprime hdvd))) hnn
  have harch : Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) ≤
      Real.log (c : ℝ) / 2 + Real.log 2 / 2 := by
    have hsq : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≤ Real.sqrt (2 * (c : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hc_eq : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast he
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        Real.sq_sqrt (Nat.cast_nonneg b : (0 : ℝ) ≤ b),
        sq_nonneg (Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ))]
    calc Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))
        ≤ Real.log (Real.sqrt (2 * (c : ℝ))) := Real.log_le_log (by positivity) hsq
      _ = Real.log (c : ℝ) / 2 + Real.log 2 / 2 := by
          rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by exact_mod_cast (show c ≠ 0 by omega))]
          ring
  rw [hv0, twoGain_0_eq] at hm
  exact nat_lt_two_pow_of_log_lt (by omega) (by
    push_cast
    linarith [budget_max_le, Real.log_two_gt_d9])

/-- Every coprime mixed `(4, 4, 6)` triple has odd `c < 2 ^ 44`. -/
theorem full6_c_odd_and_lt_pow44 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc6 : Full 6 c) :
    ¬ (2 ∣ c) ∧ c < 2 ^ 44 := by
  have fc5 : Full 5 c := fun p hp hd => (fc6 p hp hd).trans' (by decide)
  have fc4 : Full 4 c := fun p hp hd => (fc6 p hp hd).trans' (by decide)
  have hodd2 := not_even_c_of_full5_c ha hb he hab fa fb fc5
  refine ⟨hodd2, ?_⟩
  have hc42 := (four_full_c_in_window74 ha hb he hab fa fb fc4).1
  have hm := sharp_sum_master one_lt_qStar ha hb he hab fa fb fc4 hc42
  have hv0 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hodd2
  have hodd : (0.57847 : ℝ) * Real.log (c : ℝ)
      ≤ ∑ p ∈ c.primeFactors.erase 2,
          oddRate qStar (c.factorization p) * (c.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hs := sum_odd_primeFactors_log (show 0 < c by omega)
    rw [hv0, Nat.cast_zero, zero_mul, sub_zero] at hs
    rw [← hs, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hdvd := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hnn : 0 ≤ (c.factorization p : ℝ) * Real.log (p : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_le))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (oddRate_6_ge.trans (oddRate_mono one_lt_qStar (by decide) (fc6 p hprime hdvd))) hnn
  have harch : Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) ≤
      Real.log (c : ℝ) / 2 + Real.log 2 / 2 := by
    have hsq : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≤ Real.sqrt (2 * (c : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hc_eq : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast he
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        Real.sq_sqrt (Nat.cast_nonneg b : (0 : ℝ) ≤ b),
        sq_nonneg (Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ))]
    calc Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))
        ≤ Real.log (Real.sqrt (2 * (c : ℝ))) := Real.log_le_log (by positivity) hsq
      _ = Real.log (c : ℝ) / 2 + Real.log 2 / 2 := by
          rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by exact_mod_cast (show c ≠ 0 by omega))]
          ring
  rw [hv0, twoGain_0_eq] at hm
  exact nat_lt_two_pow_of_log_lt (by omega) (by
    push_cast
    linarith [budget_max_le, Real.log_two_gt_d9])

/-! ### Unbalanced bounds (both `T = c` and swapped `T = a` when `2 ∣ a`) -/

private lemma sum_ratio_lt {a b c k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c)
    (lam e : ℝ) (hlam0 : 0 ≤ lam) (hlam_half : lam ≤ 1 / 2)
    (ha_le : (a : ℝ) ≤ lam * (c : ℝ))
    (he_ge : e ≤ twoGain qStar (c.factorization 2) - 0.54642 * (c.factorization 2 : ℝ))
    (hnum : Real.log (Real.sqrt lam + Real.sqrt (1 - lam)) + (1 - e) * Real.log 2 + 0.63496
      < 0.04642 * (k : ℝ) * Real.log 2) :
    c < 2 ^ k := by
  have hp := per_prime_sum_ineq ha hb he hab fa fb fc
  have harch := log_sqrt_add_ratio_le (show 0 < c by omega) he hlam0 (by linarith) ha_le hlam_half
  have hnn5 := oddLogPartEq_nonneg c 5
  have hnn6 := oddLogPartEq_nonneg c 6
  have hnn7 := oddLogPartGe_nonneg c 7
  have hl2 := log_two_pos
  apply nat_lt_two_pow_of_log_lt (by omega)
  nlinarith

private lemma diff_ratio_lt {a b c k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c)
    (lam e : ℝ) (hlam0 : 0 < lam)
    (ha_ge : lam * (c : ℝ) ≤ (a : ℝ))
    (he_ge : e ≤ twoGain qStar (a.factorization 2) - 0.54642 * (a.factorization 2 : ℝ))
    (hnum : Real.log (1 + Real.sqrt (1 - lam)) - 0.54642 * Real.log lam
        + (1 - e) * Real.log 2 + 0.63496
      < 0.04642 * (k : ℝ) * Real.log 2) :
    c < 2 ^ k := by
  have hp := per_prime_diff_ineq ha hb he hab fa fb fc
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have harch := log_sqrt_diff_ratio_le (show 0 < c by omega) he ha_ge
  have hlog_a : Real.log lam + Real.log (c : ℝ) ≤ Real.log (a : ℝ) := by
    rw [← Real.log_mul hlam0.ne' hc_pos.ne']
    exact Real.log_le_log (by positivity) ha_ge
  have hnn5 := oddLogPartEq_nonneg a 5
  have hnn6 := oddLogPartEq_nonneg a 6
  have hnn7 := oddLogPartGe_nonneg a 7
  have hl2 := log_two_pos
  apply nat_lt_two_pow_of_log_lt (by omega)
  nlinarith

private lemma odd_c_excess_ge {c : ℕ} (hodd : ¬ 2 ∣ c) :
    (-1 : ℝ) ≤ twoGain qStar (c.factorization 2) - 0.54642 * (c.factorization 2 : ℝ) := by
  rw [Nat.factorization_eq_zero_of_not_dvd hodd, twoGain_0_eq]
  norm_num

theorem even_c_lt_pow59_of_ratio_10 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2 : 2 ∣ c) (hr : 9 * a ≤ b) :
    c < 2 ^ 59 := by
  refine sum_ratio_lt ha hb he hab fa fb fc (1 / 10) (1.72704 - 0.54642 * 4)
    (by norm_num) (by norm_num) ?_ (twoGain_ge_of_four_le (fc 2 Nat.prime_two h2)) ?_
  · have : 10 * a ≤ c := by omega
    have : (10 : ℝ) * a ≤ c := by exact_mod_cast this
    linarith
  · push_cast; beal_num

theorem even_c_lt_pow54_of_ratio_100 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2 : 2 ∣ c) (hr : 99 * a ≤ b) :
    c < 2 ^ 54 := by
  refine sum_ratio_lt ha hb he hab fa fb fc (1 / 100) (1.72704 - 0.54642 * 4)
    (by norm_num) (by norm_num) ?_ (twoGain_ge_of_four_le (fc 2 Nat.prime_two h2)) ?_
  · have : 100 * a ≤ c := by omega
    have : (100 : ℝ) * a ≤ c := by exact_mod_cast this
    linarith
  · push_cast; beal_num

theorem odd_c_lt_pow71_of_small_a_10 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hodd : ¬ 2 ∣ c) (hr : 9 * a ≤ b) :
    c < 2 ^ 71 := by
  refine sum_ratio_lt ha hb he hab fa fb fc (1 / 10) (-1)
    (by norm_num) (by norm_num) ?_ (odd_c_excess_ge hodd) ?_
  · have : 10 * a ≤ c := by omega
    have : (10 : ℝ) * a ≤ c := by exact_mod_cast this
    linarith
  · push_cast; beal_num

theorem odd_c_lt_pow66_of_small_a_100 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hodd : ¬ 2 ∣ c) (hr : 99 * a ≤ b) :
    c < 2 ^ 66 := by
  refine sum_ratio_lt ha hb he hab fa fb fc (1 / 100) (-1)
    (by norm_num) (by norm_num) ?_ (odd_c_excess_ge hodd) ?_
  · have : 100 * a ≤ c := by omega
    have : (100 : ℝ) * a ≤ c := by exact_mod_cast this
    linarith
  · push_cast; beal_num

/-- Swapped `T = a, X = c, Y = b` bounds when `2 ∣ a` and `a / c ≥ 0.7, 0.75, 0.8, 0.9, 0.95, 0.99`. -/
theorem even_a_lt_pow71_of_ratio_7_10 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2a : 2 ∣ a) (hr : 7 * b ≤ 3 * a) :
    c < 2 ^ 71 := by
  refine diff_ratio_lt ha hb he hab fa fb fc (7 / 10) (1.72704 - 0.54642 * 4)
    (by norm_num) ?_ (twoGain_ge_of_four_le (fa 2 Nat.prime_two h2a)) ?_
  · have : 7 * c ≤ 10 * a := by omega
    have : (7 : ℝ) * c ≤ 10 * a := by exact_mod_cast this
    linarith
  · push_cast; beal_num

theorem even_a_lt_pow69_of_ratio_3_4 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2a : 2 ∣ a) (hr : 3 * b ≤ a) :
    c < 2 ^ 69 := by
  refine diff_ratio_lt ha hb he hab fa fb fc (3 / 4) (1.72704 - 0.54642 * 4)
    (by norm_num) ?_ (twoGain_ge_of_four_le (fa 2 Nat.prime_two h2a)) ?_
  · have : 3 * c ≤ 4 * a := by omega
    have : (3 : ℝ) * c ≤ 4 * a := by exact_mod_cast this
    linarith
  · push_cast; beal_num

theorem even_a_lt_pow67_of_ratio_4_5 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2a : 2 ∣ a) (hr : 4 * b ≤ a) :
    c < 2 ^ 67 := by
  refine diff_ratio_lt ha hb he hab fa fb fc (4 / 5) (1.72704 - 0.54642 * 4)
    (by norm_num) ?_ (twoGain_ge_of_four_le (fa 2 Nat.prime_two h2a)) ?_
  · have : 4 * c ≤ 5 * a := by omega
    have : (4 : ℝ) * c ≤ 5 * a := by exact_mod_cast this
    linarith
  · push_cast; beal_num

theorem even_a_lt_pow62_of_ratio_9_10 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2a : 2 ∣ a) (hr : 9 * b ≤ a) :
    c < 2 ^ 62 := by
  refine diff_ratio_lt ha hb he hab fa fb fc (9 / 10) (1.72704 - 0.54642 * 4)
    (by norm_num) ?_ (twoGain_ge_of_four_le (fa 2 Nat.prime_two h2a)) ?_
  · have : 9 * c ≤ 10 * a := by omega
    have : (9 : ℝ) * c ≤ 10 * a := by exact_mod_cast this
    linarith
  · push_cast; beal_num

theorem even_a_lt_pow59_of_ratio_19_20 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2a : 2 ∣ a) (hr : 19 * b ≤ a) :
    c < 2 ^ 59 := by
  refine diff_ratio_lt ha hb he hab fa fb fc (19 / 20) (1.72704 - 0.54642 * 4)
    (by norm_num) ?_ (twoGain_ge_of_four_le (fa 2 Nat.prime_two h2a)) ?_
  · have : 19 * c ≤ 20 * a := by omega
    have : (19 : ℝ) * c ≤ 20 * a := by exact_mod_cast this
    linarith
  · push_cast; beal_num

theorem even_a_lt_pow55_of_ratio_99_100 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2a : 2 ∣ a) (hr : 99 * b ≤ a) :
    c < 2 ^ 55 := by
  refine diff_ratio_lt ha hb he hab fa fb fc (99 / 100) (1.72704 - 0.54642 * 4)
    (by norm_num) ?_ (twoGain_ge_of_four_le (fa 2 Nat.prime_two h2a)) ?_
  · have : 99 * c ≤ 100 * a := by omega
    have : (99 : ℝ) * c ≤ 100 * a := by exact_mod_cast this
    linarith
  · push_cast; beal_num

/-- When `b ≤ a` and `2 ^ m ∣ a`, `v_2(a)` yields strong cutoffs and kills `m ≥ 29`. -/
theorem even_a_lt_pow71_of_half_pow6 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hba : b ≤ a) (hd6 : 2 ^ 6 ∣ a) :
    c < 2 ^ 71 := by
  have hm := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp hd6
  refine diff_ratio_lt ha hb he hab fa fb fc (1 / 2) (3.26225 - 0.54642 * 6)
    (by norm_num) ?_ (twoGain_ge_of_six_le hm) ?_
  · have : c ≤ 2 * a := by omega
    have : (c : ℝ) ≤ 2 * a := by exact_mod_cast this
    linarith
  · push_cast; beal_num

theorem even_a_lt_pow66_of_half_pow8 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hba : b ≤ a) (hd8 : 2 ^ 8 ∣ a) :
    c < 2 ^ 66 := by
  have hm := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp hd8
  refine diff_ratio_lt ha hb he hab fa fb fc (1 / 2) (4.57429 - 0.54642 * 8)
    (by norm_num) ?_ (twoGain_ge_of_eight_le hm) ?_
  · have : c ≤ 2 * a := by omega
    have : (c : ℝ) ≤ 2 * a := by exact_mod_cast this
    linarith
  · push_cast; beal_num

theorem even_a_lt_pow59_of_half_pow12 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hba : b ≤ a) (hd12 : 2 ^ 12 ∣ a) :
    c < 2 ^ 59 := by
  have hm := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp hd12
  have h12 := twoGain_ge_linear_12 hm
  have hm_r : (12 : ℝ) ≤ a.factorization 2 := by exact_mod_cast hm
  refine diff_ratio_lt ha hb he hab fa fb fc (1 / 2) (0.59350 * 12 - 0.06075 - 0.54642 * 12)
    (by norm_num) ?_ (by linarith) ?_
  · have : c ≤ 2 * a := by omega
    have : (c : ℝ) ≤ 2 * a := by exact_mod_cast this
    linarith
  · push_cast; beal_num

theorem not_pow29_dvd_a_of_half {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hba : b ≤ a) :
    ¬ (2 ^ 29 ∣ a) := by
  intro hd29
  have hc42 := (four_full_c_in_window74 ha hb he hab fa fb fc).1
  have hm := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp hd29
  have h12 := twoGain_ge_linear_12 (hm.trans' (by decide))
  have hm_r : (29 : ℝ) ≤ a.factorization 2 := by exact_mod_cast hm
  have hlt : c < 2 ^ 42 := diff_ratio_lt ha hb he hab fa fb fc (1 / 2)
    (0.59350 * 29 - 0.06075 - 0.54642 * 29)
    (by norm_num)
    (by
      have : c ≤ 2 * a := by omega
      have : (c : ℝ) ≤ 2 * a := by exact_mod_cast this
      linarith)
    (by linarith)
    (by push_cast; beal_num)
  omega

theorem not_pow16_dvd_a_of_ratio_4_5 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hr : 4 * b ≤ a) :
    ¬ (2 ^ 16 ∣ a) := by
  intro hd16
  have hc42 := (four_full_c_in_window74 ha hb he hab fa fb fc).1
  have hm := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp hd16
  have h12 := twoGain_ge_linear_12 (hm.trans' (by decide))
  have hm_r : (16 : ℝ) ≤ a.factorization 2 := by exact_mod_cast hm
  have hlt : c < 2 ^ 42 := diff_ratio_lt ha hb he hab fa fb fc (4 / 5)
    (0.59350 * 16 - 0.06075 - 0.54642 * 16)
    (by norm_num)
    (by
      have : 4 * c ≤ 5 * a := by omega
      have : (4 : ℝ) * c ≤ 5 * a := by exact_mod_cast this
      linarith)
    (by linarith)
    (by push_cast; beal_num)
  omega

theorem not_pow12_dvd_a_of_ratio_9_10 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hr : 9 * b ≤ a) :
    ¬ (2 ^ 12 ∣ a) := by
  intro hd12
  have hc42 := (four_full_c_in_window74 ha hb he hab fa fb fc).1
  have hm := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp hd12
  have h12 := twoGain_ge_linear_12 hm
  have hm_r : (12 : ℝ) ≤ a.factorization 2 := by exact_mod_cast hm
  have hlt : c < 2 ^ 42 := diff_ratio_lt ha hb he hab fa fb fc (9 / 10)
    (0.59350 * 12 - 0.06075 - 0.54642 * 12)
    (by norm_num)
    (by
      have : 9 * c ≤ 10 * a := by omega
      have : (9 : ℝ) * c ≤ 10 * a := by exact_mod_cast this
      linarith)
    (by linarith)
    (by push_cast; beal_num)
  omega

/-! ### Integration with `Mask50` and all four original root targets -/

/-- The remaining even-`c` region after `r27_sharp_fiber4`. -/
def EvenCRemaining : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b →
    Full 4 a → Full 4 b → Full 4 c →
    4 ≤ c.factorization 2 → c.factorization 2 ≤ 11 →
    2 ^ 42 ≤ c → c < 2 ^ evenCMaxPow (c.factorization 2) → False

/-- The remaining odd-`c` region (ordered with the unique even summand placed first: `2 ∣ a`). -/
def OddCRemaining : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
    Full 4 a → Full 4 b → Full 4 c →
    2 ∣ a → ¬ 2 ∣ c →
    2 ^ 42 ≤ c → c < 2 ^ 74 →
    (7 * b ≤ 3 * a → c < 2 ^ 71) →
    (4 * b ≤ a → c < 2 ^ 67) →
    (9 * b ≤ a → c < 2 ^ 62) →
    (99 * b ≤ a → c < 2 ^ 55) →
    (b ≤ a → ¬ 2 ^ 29 ∣ a) →
    (4 * b ≤ a → ¬ 2 ^ 16 ∣ a) →
    (9 * b ≤ a → ¬ 2 ^ 12 ∣ a) →
    (9 * a ≤ b → c < 2 ^ 71) →
    (99 * a ≤ b → c < 2 ^ 66) → False

/-- Given any `Mask50` exclusion (`c < 2 ^ 50`), only `v_2(c) ∈ {4, 5, 6}` survive for even `c`. -/
theorem even_c_only_4_5_6_of_window50
    (h50 : ∀ a b c : ℕ, Full 4 a → Full 4 b → Full 4 c → a.Coprime b → c < 2 ^ 50 → a + b ≠ c)
    (h4 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b → Full 4 a → Full 4 b → Full 4 c →
      c.factorization 2 = 4 → 2 ^ 50 ≤ c → c < 2 ^ 62 → False)
    (h5 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b → Full 4 a → Full 4 b → Full 4 c →
      c.factorization 2 = 5 → 2 ^ 50 ≤ c → c < 2 ^ 57 → False)
    (h6 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b → Full 4 a → Full 4 b → Full 4 c →
      c.factorization 2 = 6 → 2 ^ 50 ≤ c → c < 2 ^ 53 → False) :
    EvenCRemaining := by
  intro a b c ha hab_lt he hab fa fb fc hm4 hm11 _ hlt
  rcases Nat.lt_or_ge c (2 ^ 50) with hc50 | hc50
  · exact h50 a b c fa fb fc hab hc50 he
  · rcases Nat.lt_or_ge (c.factorization 2) 7 with hm7 | hm7
    · have : c.factorization 2 = 4 ∨ c.factorization 2 = 5 ∨ c.factorization 2 = 6 := by omega
      rcases this with e | e | e
      · rw [e] at hlt; exact h4 a b c ha hab_lt he hab fa fb fc e hc50 hlt
      · rw [e] at hlt; exact h5 a b c ha hab_lt he hab fa fb fc e hc50 hlt
      · rw [e] at hlt; exact h6 a b c ha hab_lt he hab fa fb fc e hc50 hlt
    · have hd7 : 2 ^ 7 ∣ c :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hm7
      have := even_c_lt_pow50_of_pow7_dvd ha (by omega) he hab fa fb fc hd7
      omega

/-- **Unconditional reduction of all four original root targets to the shrunk window.** -/
theorem all_four_targets_of_shrunk_window
    (heven : EvenCRemaining) (hodd : OddCRemaining) :
    Target_JSP000780_FourFull ∧ Target_JSP000780_HigherPowerful ∧
    Erdos939.Erdos939Sums 4 = ∅ ∧ ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty) := by
  have hmain : Target_JSP000780_FourFull := by
    intro a b c ha hb _ hab fa fb fc heq
    have ⟨hc42, hc74⟩ := four_full_c_in_window74 ha hb heq hab fa fb fc
    have hab_ne : a ≠ b := by
      intro h; subst h
      have : a = 1 := by simpa using hab
      omega
    by_cases h2c : 2 ∣ c
    · have ⟨hm4, hm11⟩ := even_c_val2_range ha hb heq hab fa fb fc h2c
      have hlt := even_c_stratified_lt ha hb heq hab fa fb fc h2c
      rcases Nat.lt_or_gt_of_ne hab_ne with hlt_ab | hgt_ab
      · exact heven a b c ha hlt_ab heq hab fa fb fc hm4 hm11 hc42 hlt
      · exact heven b a c hb hgt_ab (by omega) hab.symm fb fa fc hm4 hm11 hc42 hlt
    · have hpar : 2 ∣ a ∨ 2 ∣ b := by omega
      rcases hpar with h2a | h2b
      · exact hodd a b c ha hb heq hab fa fb fc h2a h2c hc42 hc74
          (even_a_lt_pow71_of_ratio_7_10 ha hb heq hab fa fb fc h2a)
          (even_a_lt_pow67_of_ratio_4_5 ha hb heq hab fa fb fc h2a)
          (even_a_lt_pow62_of_ratio_9_10 ha hb heq hab fa fb fc h2a)
          (even_a_lt_pow55_of_ratio_99_100 ha hb heq hab fa fb fc h2a)
          (not_pow29_dvd_a_of_half ha hb heq hab fa fb fc)
          (not_pow16_dvd_a_of_ratio_4_5 ha hb heq hab fa fb fc)
          (not_pow12_dvd_a_of_ratio_9_10 ha hb heq hab fa fb fc)
          (odd_c_lt_pow71_of_small_a_10 ha hb heq hab fa fb fc h2c)
          (odd_c_lt_pow66_of_small_a_100 ha hb heq hab fa fb fc h2c)
      · exact hodd b a c hb ha (by omega) hab.symm fb fa fc h2b h2c hc42 hc74
          (even_a_lt_pow71_of_ratio_7_10 hb ha (by omega) hab.symm fb fa fc h2b)
          (even_a_lt_pow67_of_ratio_4_5 hb ha (by omega) hab.symm fb fa fc h2b)
          (even_a_lt_pow62_of_ratio_9_10 hb ha (by omega) hab.symm fb fa fc h2b)
          (even_a_lt_pow55_of_ratio_99_100 hb ha (by omega) hab.symm fb fa fc h2b)
          (not_pow29_dvd_a_of_half hb ha (by omega) hab.symm fb fa fc)
          (not_pow16_dvd_a_of_ratio_4_5 hb ha (by omega) hab.symm fb fa fc)
          (not_pow12_dvd_a_of_ratio_9_10 hb ha (by omega) hab.symm fb fa fc)
          (odd_c_lt_pow71_of_small_a_10 hb ha (by omega) hab.symm fb fa fc h2c)
          (odd_c_lt_pow66_of_small_a_100 hb ha (by omega) hab.symm fb fa fc h2c)
  exact ⟨hmain, fourFull_implies_higherPowerful hmain,
    fourFull_iff_formalConjectures_r4_empty.mp hmain,
    fourFull_refutes_formalConjectures_erdos939 hmain⟩

end JSP000780.SharpFiberFour
