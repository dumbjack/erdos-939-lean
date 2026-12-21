module
public import Erdos939.SharpFiberFourCore
public import OAI.NumberTheory.Beal.Numerics

@[expose] public section

/-!
# Certified Numerical Bounds at `qStar = 8 / 3`

All real inequalities are discharged via `OAI.NumberTheory.Beal.Numerics` (`beal_num`).
-/

noncomputable section

namespace JSP000780.SharpFiberFour

open Real OAI.NumberTheory.Beal.Cyclic

theorem budget_qStar_le : Real.log 4 + budget qStar ≤ 0.63496 := by
  unfold qStar budget
  beal_num

theorem oddRate_4_ge : (0.54642 : ℝ) ≤ oddRate qStar 4 := by
  unfold oddRate qStar Shape.score
  beal_num

theorem oddRate_5_ge : (0.56726 : ℝ) ≤ oddRate qStar 5 := by
  unfold oddRate qStar Shape.score
  beal_num

theorem oddRate_6_ge : (0.57847 : ℝ) ≤ oddRate qStar 6 := by
  unfold oddRate qStar Shape.score
  beal_num

theorem oddRate_7_ge : (0.58520 : ℝ) ≤ oddRate qStar 7 := by
  unfold oddRate qStar Shape.score
  beal_num

theorem oddRate_8_ge : (0.58955 : ℝ) ≤ oddRate qStar 8 := by
  unfold oddRate qStar Shape.score
  beal_num

theorem oddRate_ge_decomp {m : ℕ} (hm : 4 ≤ m) :
    (0.54642 : ℝ) + (if m = 5 then 0.02084 else 0) +
      (if m = 6 then 0.03205 else 0) + (if 7 ≤ m then 0.03878 else 0)
      ≤ oddRate qStar m := by
  by_cases h5 : m = 5
  · subst h5; norm_num; linarith [oddRate_5_ge]
  by_cases h6 : m = 6
  · subst h6; norm_num; linarith [oddRate_6_ge]
  by_cases h7 : 7 ≤ m
  · simp only [h5, h6, h7, ↓reduceIte]
    linarith [oddRate_7_ge, oddRate_mono one_lt_qStar (by decide) h7]
  · have h4 : m = 4 := by omega
    subst h4; norm_num; linarith [oddRate_4_ge]

theorem twoGain_0_eq : twoGain qStar 0 = -1 := by simp [twoGain]

theorem twoGain_4_ge : (1.72704 : ℝ) ≤ twoGain qStar 4 := by
  unfold twoGain qStar Shape.score
  simp only [show ¬ (4 : ℕ) ≤ 3 by decide, ↓reduceIte]
  beal_num

theorem twoGain_5_ge : (2.52741 : ℝ) ≤ twoGain qStar 5 := by
  unfold twoGain qStar Shape.score
  simp only [show ¬ (5 : ℕ) ≤ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
  beal_num

theorem twoGain_6_ge : (3.26225 : ℝ) ≤ twoGain qStar 6 := by
  unfold twoGain qStar Shape.score
  simp only [show ¬ (6 : ℕ) ≤ 3 by decide, show (6 : ℕ) ≠ 4 by decide, ↓reduceIte]
  beal_num

theorem twoGain_7_ge : (3.93103 : ℝ) ≤ twoGain qStar 7 := by
  unfold twoGain qStar Shape.score
  simp only [show ¬ (7 : ℕ) ≤ 3 by decide, show (7 : ℕ) ≠ 4 by decide, ↓reduceIte]
  beal_num

theorem twoGain_8_ge : (4.57429 : ℝ) ≤ twoGain qStar 8 := by
  unfold twoGain qStar Shape.score
  simp only [show ¬ (8 : ℕ) ≤ 3 by decide, show (8 : ℕ) ≠ 4 by decide, ↓reduceIte]
  beal_num

theorem twoGain_9_ge : (5.20474 : ℝ) ≤ twoGain qStar 9 := by
  unfold twoGain qStar Shape.score
  simp only [show ¬ (9 : ℕ) ≤ 3 by decide, show (9 : ℕ) ≠ 4 by decide, ↓reduceIte]
  beal_num

theorem twoGain_10_ge : (5.82778 : ℝ) ≤ twoGain qStar 10 := by
  unfold twoGain qStar Shape.score
  simp only [show ¬ (10 : ℕ) ≤ 3 by decide, show (10 : ℕ) ≠ 4 by decide, ↓reduceIte]
  beal_num

theorem twoGain_11_ge : (6.44613 : ℝ) ≤ twoGain qStar 11 := by
  unfold twoGain qStar Shape.score
  simp only [show ¬ (11 : ℕ) ≤ 3 by decide, show (11 : ℕ) ≠ 4 by decide, ↓reduceIte]
  beal_num

private theorem score_short_12_ge : (0.74745 : ℝ) ≤ Shape.score qStar 0 1 (8 / 9) := by
  unfold qStar Shape.score
  beal_num

private theorem score_long_12_ge : (0.43955 : ℝ) ≤ Shape.score qStar (Real.log 2 / 2) 1 (9 / 10) := by
  unfold qStar Shape.score
  beal_num

/-- Uniform linear lower bound on `twoGain qStar m` for all `m ≥ 12`. -/
theorem twoGain_ge_linear_12 {m : ℕ} (hm : 12 ≤ m) :
    (0.59350 : ℝ) * (m : ℝ) - 0.06075 ≤ twoGain qStar m := by
  have hlin := twoGain_ge_linear one_lt_qStar (m₀ := 12) (by decide) hm
  have hm_r : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : (0.74745 : ℝ) ≤ Shape.score qStar 0 1 ((((12 : ℕ) : ℝ) - 4) / (((12 : ℕ) : ℝ) - 3)) := by
    convert score_short_12_ge using 2; norm_num
  have hl : (0.43955 : ℝ) ≤
      Shape.score qStar (Real.log 2 / 2) 1 ((((12 : ℕ) : ℝ) - 3) / (((12 : ℕ) : ℝ) - 2)) := by
    convert score_long_12_ge using 2; norm_num
  nlinarith

theorem twoGain_ge_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    (1.72704 - 0.54642 * 4 : ℝ) ≤ twoGain qStar m - 0.54642 * (m : ℝ) := by
  rcases Nat.lt_or_ge m 12 with hlt | hge
  · interval_cases m
    · norm_num; linarith [twoGain_4_ge]
    · norm_num; linarith [twoGain_5_ge]
    · norm_num; linarith [twoGain_6_ge]
    · norm_num; linarith [twoGain_7_ge]
    · norm_num; linarith [twoGain_8_ge]
    · norm_num; linarith [twoGain_9_ge]
    · norm_num; linarith [twoGain_10_ge]
    · norm_num; linarith [twoGain_11_ge]
  · have h12 := twoGain_ge_linear_12 hge
    have hm_r : (12 : ℝ) ≤ m := by exact_mod_cast hge
    linarith

theorem twoGain_ge_of_five_le_rate5 {m : ℕ} (hm : 5 ≤ m) :
    (2.52741 - 0.56726 * 5 : ℝ) ≤ twoGain qStar m - 0.56726 * (m : ℝ) := by
  rcases Nat.lt_or_ge m 12 with hlt | hge
  · interval_cases m
    · norm_num; linarith [twoGain_5_ge]
    · norm_num; linarith [twoGain_6_ge]
    · norm_num; linarith [twoGain_7_ge]
    · norm_num; linarith [twoGain_8_ge]
    · norm_num; linarith [twoGain_9_ge]
    · norm_num; linarith [twoGain_10_ge]
    · norm_num; linarith [twoGain_11_ge]
  · have h12 := twoGain_ge_linear_12 hge
    have hm_r : (12 : ℝ) ≤ m := by exact_mod_cast hge
    linarith

theorem twoGain_ge_of_six_le {m : ℕ} (hm : 6 ≤ m) :
    (3.26225 - 0.54642 * 6 : ℝ) ≤ twoGain qStar m - 0.54642 * (m : ℝ) := by
  rcases Nat.lt_or_ge m 12 with hlt | hge
  · interval_cases m
    · norm_num; linarith [twoGain_6_ge]
    · norm_num; linarith [twoGain_7_ge]
    · norm_num; linarith [twoGain_8_ge]
    · norm_num; linarith [twoGain_9_ge]
    · norm_num; linarith [twoGain_10_ge]
    · norm_num; linarith [twoGain_11_ge]
  · have h12 := twoGain_ge_linear_12 hge
    have hm_r : (12 : ℝ) ≤ m := by exact_mod_cast hge
    linarith

theorem twoGain_ge_of_seven_le {m : ℕ} (hm : 7 ≤ m) :
    (3.93103 - 0.54642 * 7 : ℝ) ≤ twoGain qStar m - 0.54642 * (m : ℝ) := by
  rcases Nat.lt_or_ge m 12 with hlt | hge
  · interval_cases m
    · norm_num; linarith [twoGain_7_ge]
    · norm_num; linarith [twoGain_8_ge]
    · norm_num; linarith [twoGain_9_ge]
    · norm_num; linarith [twoGain_10_ge]
    · norm_num; linarith [twoGain_11_ge]
  · have h12 := twoGain_ge_linear_12 hge
    have hm_r : (12 : ℝ) ≤ m := by exact_mod_cast hge
    linarith

theorem twoGain_ge_of_eight_le {m : ℕ} (hm : 8 ≤ m) :
    (4.57429 - 0.54642 * 8 : ℝ) ≤ twoGain qStar m - 0.54642 * (m : ℝ) := by
  rcases Nat.lt_or_ge m 12 with hlt | hge
  · interval_cases m
    · norm_num; linarith [twoGain_8_ge]
    · norm_num; linarith [twoGain_9_ge]
    · norm_num; linarith [twoGain_10_ge]
    · norm_num; linarith [twoGain_11_ge]
  · have h12 := twoGain_ge_linear_12 hge
    have hm_r : (12 : ℝ) ≤ m := by exact_mod_cast hge
    linarith

theorem log_sqrt_add_ratio_le {a b c : ℕ} (hc : 0 < c) (he : a + b = c)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (ha_le : (a : ℝ) ≤ lam * (c : ℝ))
    (hlam_half : lam ≤ 1 / 2) :
    Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) ≤
      Real.log (c : ℝ) / 2 + Real.log (Real.sqrt lam + Real.sqrt (1 - lam)) := by
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  have hsqc_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hc_pos
  set t : ℝ := (a : ℝ) / (c : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht_lam : t ≤ lam := (div_le_iff₀ hc_pos).mpr ha_le
  have hb_eq : (b : ℝ) / (c : ℝ) = 1 - t := by
    have : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast he
    dsimp only [t]
    field_simp [hc_pos.ne']
    linarith
  have hmono : Real.sqrt t + Real.sqrt (1 - t) ≤ Real.sqrt lam + Real.sqrt (1 - lam) := by
    have hsq : (Real.sqrt t + Real.sqrt (1 - t)) ^ 2 ≤ (Real.sqrt lam + Real.sqrt (1 - lam)) ^ 2 := by
      rw [add_sq, add_sq, Real.sq_sqrt ht0, Real.sq_sqrt (by linarith),
        Real.sq_sqrt hlam0, Real.sq_sqrt (by linarith)]
      have hprod : Real.sqrt t * Real.sqrt (1 - t) ≤ Real.sqrt lam * Real.sqrt (1 - lam) := by
        rw [← Real.sqrt_mul ht0, ← Real.sqrt_mul hlam0]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hfac : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) =
      Real.sqrt (c : ℝ) * (Real.sqrt t + Real.sqrt (1 - t)) := by
    rw [mul_add, ← Real.sqrt_mul hc_pos.le, ← Real.sqrt_mul hc_pos.le]
    have hct : (c : ℝ) * t = (a : ℝ) := mul_div_cancel₀ _ hc_pos.ne'
    have hcb : (c : ℝ) * (1 - t) = (b : ℝ) := by
      rw [← hb_eq]; exact mul_div_cancel₀ _ hc_pos.ne'
    rw [hct, hcb]
  have hst_pos : 0 < Real.sqrt t + Real.sqrt (1 - t) := by
    have h1 : (1 : ℝ) ≤ (Real.sqrt t + Real.sqrt (1 - t)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt ht0, Real.sq_sqrt (by linarith)]
      nlinarith [Real.sqrt_nonneg t, Real.sqrt_nonneg (1 - t)]
    nlinarith [Real.sqrt_nonneg t, Real.sqrt_nonneg (1 - t)]
  rw [hfac, Real.log_mul hsqc_pos.ne' hst_pos.ne', Real.log_sqrt hc_pos.le]
  linarith [Real.log_le_log hst_pos hmono]

theorem log_sqrt_diff_ratio_le {a b c : ℕ} (hc : 0 < c) (he : a + b = c)
    {lam : ℝ} (ha_ge : lam * (c : ℝ) ≤ (a : ℝ)) :
    Real.log (Real.sqrt (c : ℝ) + Real.sqrt (b : ℝ)) ≤
      Real.log (c : ℝ) / 2 + Real.log (1 + Real.sqrt (1 - lam)) := by
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  have hsqc_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hc_pos
  have hb_le : (b : ℝ) ≤ (1 - lam) * (c : ℝ) := by
    have : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast he
    linarith
  have hsq_le : Real.sqrt (c : ℝ) + Real.sqrt (b : ℝ) ≤
      Real.sqrt (c : ℝ) * (1 + Real.sqrt (1 - lam)) := by
    rw [mul_add, mul_one, ← Real.sqrt_mul hc_pos.le]
    linarith [Real.sqrt_le_sqrt (show (b : ℝ) ≤ (c : ℝ) * (1 - lam) by linarith)]
  have hrhs_pos : 0 < 1 + Real.sqrt (1 - lam) := by positivity
  calc Real.log (Real.sqrt (c : ℝ) + Real.sqrt (b : ℝ))
      ≤ Real.log (Real.sqrt (c : ℝ) * (1 + Real.sqrt (1 - lam))) :=
        Real.log_le_log (by positivity) hsq_le
    _ = Real.log (c : ℝ) / 2 + Real.log (1 + Real.sqrt (1 - lam)) := by
        rw [Real.log_mul hsqc_pos.ne' hrhs_pos.ne', Real.log_sqrt hc_pos.le]

end JSP000780.SharpFiberFour
