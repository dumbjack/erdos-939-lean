module
public import OAI.NumberTheory.Beal.Main
public import OAI.NumberTheory.Beal.Cyclic.Global
public import OAI.NumberTheory.Beal.Cyclic.Local
public import OAI.NumberTheory.Beal.Cyclic.LocalBridge
public import OAI.NumberTheory.Beal.Cyclic.LocalRoot
public import OAI.NumberTheory.Beal.Cyclic.LocalInactive
public import OAI.NumberTheory.Beal.Cyclic.Score
public import OAI.NumberTheory.Beal.Cyclic.Shape
public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
public import OAI.NumberTheory.Beal.Cyclic.FiberLocal
public import OAI.NumberTheory.Beal.Jets
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Sharp `Shape.square` (`Fiber.four`) Unconditional Master Inequality

Unlike upstream `Cyclic.Fiber.four` (which unconditionally drops `- log 2` at `p = 2` via
`Fiber.four.totalLoss = log 2`, fixing `q = 21/8` and a single flat rate `j = 0.54638`),
this module invokes `Cyclic.global_of_spectral Spectral.inequality Cyclic.localBridge`
directly on `Shape.square` for any frequency parameter `q > 1` and extracts:

1. **Active `p = 2` gain** (`twoGain q m`) whenever `2 ^ m ‖ T` (`m ≥ 4`): by
   `JExact.peel_sq_one` (with `w = 1`), the two square roots `±r` of `X / Y = 1 + T / Y`
   satisfy `JExact (r - 1) (m - 1) (m - 2)` and `JExact (-r - (-1)) (m - 1) (m - 2)`
   (up to swapping `r` and `-r`), giving `m - 1 - wild 2 = m - 2 ≥ 2 > 1 = vd 2` for every
   `m ≥ 4`. The short slot (`ε true = 1`, depth `m - 3`) uses `Shape.Local.light` at `m = 4`
   and `Shape.Local.active` at `m ≥ 5`; the long slot (`ε false = -1`, depth `m - 2`) uses
   `Shape.Local.active` for all `m ≥ 4`.
2. **Exact per-prime exponent rate** (`oddRate q m`) at every odd prime `p ∣ T` with
   `m = T.factorization p ≥ 4`, instead of flooring every exponent at `m = 4`.
3. **Exact Archimedean term** `log (√|X| + √|Y|)` (no coarse `+ (1/2) log 2` rounding),
   for any signed coprime relation `X - Y = T` (`X, Y ∈ ℤ`, `T ∈ ℕ⁺`), so both
   `T = c, X = a, Y = -b` (`a + b = c`) and `T = a, X = c, Y = b` (`c - b = a`) are covered.

Everything here is 100% unconditional, depending strictly on standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

open scoped Classical BigOperators
noncomputable section

namespace JSP000780.SharpFiberFour

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- Unconditional global cyclic bound from upstream `Spectral.inequality` and `Cyclic.localBridge`. -/
theorem cyclic_global : Cyclic.Global Shape.Local :=
  Cyclic.global_of_spectral Spectral.inequality Cyclic.localBridge

/-- Optimal rational spectral parameter `q = 8 / 3` for the sharp `Shape.square` bound. -/
def qStar : ℝ := 8 / 3

theorem one_lt_qStar : (1 : ℝ) < qStar := by norm_num [qStar]

/-- Exact average per-unit score at an odd active prime `p ∣ T` with `p ^ m ‖ T`. -/
def oddRate (q : ℝ) (m : ℕ) : ℝ :=
  (Shape.score q 0 1 (((m : ℝ) - 1) / (m : ℝ)) +
    Shape.score q (Real.log 2 / 2) 1 (((m : ℝ) - 1) / (m : ℝ))) / 2

/-- Average local gain at `p = 2` when `2 ^ m ‖ T` (`m = 0` is inactive `-1`; `m ≥ 4` active). -/
def twoGain (q : ℝ) (m : ℕ) : ℝ :=
  if m ≤ 3 then -1
  else if m = 4 then (2 + (1 + Shape.score q (Real.log 2 / 2) 2 1)) / 2
  else
    ((2 + Shape.score q 0 ((m : ℝ) - 3) ((m : ℝ) - 4)) +
      (1 + Shape.score q (Real.log 2 / 2) ((m : ℝ) - 2) ((m : ℝ) - 3))) / 2

/-- Sum of `v_p(T) * log p` over odd primes `p ∣ T` with `v_p(T) = k`. -/
def oddLogPartEq (T k : ℕ) : ℝ :=
  ∑ p ∈ T.primeFactors.erase 2,
    if T.factorization p = k then (T.factorization p : ℝ) * Real.log (p : ℝ) else 0

/-- Sum of `v_p(T) * log p` over odd primes `p ∣ T` with `k ≤ v_p(T)`. -/
def oddLogPartGe (T k : ℕ) : ℝ :=
  ∑ p ∈ T.primeFactors.erase 2,
    if k ≤ T.factorization p then (T.factorization p : ℝ) * Real.log (p : ℝ) else 0

theorem oddLogPartEq_nonneg (T k : ℕ) : 0 ≤ oddLogPartEq T k := by
  unfold oddLogPartEq
  refine Finset.sum_nonneg fun p hp => ?_
  split_ifs
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1)
  · exact le_rfl

theorem oddLogPartGe_nonneg (T k : ℕ) : 0 ≤ oddLogPartGe T k := by
  unfold oddLogPartGe
  refine Finset.sum_nonneg fun p hp => ?_
  split_ifs
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1)
  · exact le_rfl

/-! ### Monotonicity and scaling of `Shape.score`, `oddRate`, and `twoGain` -/

theorem score_mono_d {q σ c d₁ d₂ : ℝ} (hq : 1 < q)
    (hd : d₁ ≤ d₂) (hd₂ : d₂ ≤ c) :
    Shape.score q σ c d₁ ≤ Shape.score q σ c d₂ := by
  unfold Shape.score
  have hqm : 0 < q - 1 := by linarith
  refine div_le_div_of_nonneg_right ?_ hqm.le
  have hprod : d₁ * (2 * c - d₁) ≤ d₂ * (2 * c - d₂) := by nlinarith
  have hsqrt : Real.sqrt (d₁ * (2 * c - d₁)) ≤ Real.sqrt (d₂ * (2 * c - d₂)) :=
    Real.sqrt_le_sqrt hprod
  have hcoef : 0 ≤ Real.exp (-σ / 2) * Real.sqrt q := by positivity
  linarith [mul_le_mul_of_nonneg_left hsqrt hcoef]

theorem oddRate_mono {q : ℝ} (hq : 1 < q) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂) :
    oddRate q m₁ ≤ oddRate q m₂ := by
  unfold oddRate
  have hm₁' : (0 : ℝ) < m₁ := by exact_mod_cast (show 0 < m₁ by omega)
  have hm₂' : (0 : ℝ) < m₂ := by exact_mod_cast (show 0 < m₂ by omega)
  have h' : (m₁ : ℝ) ≤ m₂ := by exact_mod_cast h
  have hd : ((m₁ : ℝ) - 1) / m₁ ≤ ((m₂ : ℝ) - 1) / m₂ := by
    rw [div_le_div_iff₀ hm₁' hm₂']
    nlinarith
  have hd2 : ((m₂ : ℝ) - 1) / m₂ ≤ 1 := by
    rw [div_le_one hm₂']
    linarith
  linarith [score_mono_d (σ := 0) hq hd hd2, score_mono_d (σ := Real.log 2 / 2) hq hd hd2]

theorem twoGain_ge_linear {q : ℝ} (hq : 1 < q) {m₀ m : ℕ} (hm₀ : 5 ≤ m₀) (hm : m₀ ≤ m) :
    (3 : ℝ) / 2
      + (((m : ℝ) - 3) * Shape.score q 0 1 (((m₀ : ℝ) - 4) / ((m₀ : ℝ) - 3))
      + ((m : ℝ) - 2) * Shape.score q (Real.log 2 / 2) 1 (((m₀ : ℝ) - 3) / ((m₀ : ℝ) - 2))) / 2
      ≤ twoGain q m := by
  have h1 : ¬ m ≤ 3 := by omega
  have h2 : m ≠ 4 := by omega
  simp only [twoGain, h1, h2, ↓reduceIte]
  have hm0_3 : (0 : ℝ) < (m₀ : ℝ) - 3 := by
    have : (5 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    linarith
  have hm0_2 : (0 : ℝ) < (m₀ : ℝ) - 2 := by linarith
  have hm_r : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
  have hm_3 : (0 : ℝ) < (m : ℝ) - 3 := by linarith
  have hm_2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hs_eq : Shape.score q 0 ((m : ℝ) - 3) ((m : ℝ) - 4) =
      ((m : ℝ) - 3) * Shape.score q 0 1 (((m : ℝ) - 4) / ((m : ℝ) - 3)) := by
    rw [← Shape.score_scale_one q 0 _ hm_3.le, mul_div_cancel₀ _ hm_3.ne']
  have hl_eq : Shape.score q (Real.log 2 / 2) ((m : ℝ) - 2) ((m : ℝ) - 3) =
      ((m : ℝ) - 2) * Shape.score q (Real.log 2 / 2) 1 (((m : ℝ) - 3) / ((m : ℝ) - 2)) := by
    rw [← Shape.score_scale_one q (Real.log 2 / 2) _ hm_2.le, mul_div_cancel₀ _ hm_2.ne']
  have hs_mono : Shape.score q 0 1 (((m₀ : ℝ) - 4) / ((m₀ : ℝ) - 3)) ≤
      Shape.score q 0 1 (((m : ℝ) - 4) / ((m : ℝ) - 3)) := by
    apply score_mono_d hq
    · rw [div_le_div_iff₀ hm0_3 hm_3]; nlinarith
    · rw [div_le_one hm_3]; linarith
  have hl_mono : Shape.score q (Real.log 2 / 2) 1 (((m₀ : ℝ) - 3) / ((m₀ : ℝ) - 2)) ≤
      Shape.score q (Real.log 2 / 2) 1 (((m : ℝ) - 3) / ((m : ℝ) - 2)) := by
    apply score_mono_d hq
    · rw [div_le_div_iff₀ hm0_2 hm_2]; nlinarith
    · rw [div_le_one hm_2]; linarith
  rw [hs_eq, hl_eq]
  linarith [mul_le_mul_of_nonneg_left hs_mono hm_3.le, mul_le_mul_of_nonneg_left hl_mono hm_2.le]

/-! ### Prime-sum and factorization identities -/

private lemma hasPrimeSum_finset (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℝ) :
    HasPrimeSum (fun p : Nat.Primes => if (p : ℕ) ∈ S then f (p : ℕ) else 0)
      (∑ p ∈ S, f p * Real.log (p : ℝ)) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using HasPrimeSum.zero
  | @insert a s has ih =>
    have ha : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.sum_insert has]
    refine HasPrimeSum.congr ((HasPrimeSum.single ha (f a)).add (ih hs)) fun p => ?_
    by_cases hpa : (p : ℕ) = a
    · simp [hpa, has]
    · simp [hpa]

theorem sum_odd_primeFactors_log {T : ℕ} (hT : 0 < T) :
    (∑ p ∈ T.primeFactors.erase 2, (T.factorization p : ℝ) * Real.log (p : ℝ))
      = Real.log (T : ℝ) - (T.factorization 2 : ℝ) * Real.log 2 := by
  have h1 : HasPrimeSum (fun p : Nat.Primes => (T.factorization (p : ℕ) : ℝ)) (Real.log (T : ℝ)) :=
    HasPrimeSum.factorization T
  have h2 : HasPrimeSum
      (fun p : Nat.Primes =>
        (if (p : ℕ) ∈ T.primeFactors.erase 2 then (T.factorization (p : ℕ) : ℝ) else 0)
        + (if (p : ℕ) = 2 then (T.factorization 2 : ℝ) else 0))
      ((∑ p ∈ T.primeFactors.erase 2, (T.factorization p : ℝ) * Real.log (p : ℝ))
        + (T.factorization 2 : ℝ) * Real.log (2 : ℝ)) := by
    have hodd := hasPrimeSum_finset (T.primeFactors.erase 2)
      (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
      (fun p => (T.factorization p : ℝ))
    have htwo := HasPrimeSum.single Nat.prime_two (T.factorization 2 : ℝ)
    simpa using hodd.add htwo
  have heq : (fun p : Nat.Primes => (T.factorization (p : ℕ) : ℝ)) =
      (fun p : Nat.Primes =>
        (if (p : ℕ) ∈ T.primeFactors.erase 2 then (T.factorization (p : ℕ) : ℝ) else 0)
        + (if (p : ℕ) = 2 then (T.factorization 2 : ℝ) else 0)) := by
    funext p
    by_cases hp2 : (p : ℕ) = 2
    · simp [hp2]
    · by_cases hmem : (p : ℕ) ∈ T.primeFactors
      · simp [hp2, Finset.mem_erase, hmem]
      · have hzero : T.factorization (p : ℕ) = 0 := by
          rw [Nat.mem_primeFactors] at hmem
          exact Nat.factorization_eq_zero_of_not_dvd fun hd => hmem ⟨p.prop, hd, hT.ne'⟩
        simp [hp2, Finset.mem_erase, hmem, hzero]
  have hsum := h1.eq.symm.trans ((by rw [heq] : primeSum _ = primeSum _).trans h2.eq)
  linarith

/-! ### `p`-adic valuation and local `Shape.square` witnesses -/

private lemma padicValInt_eq_factorization {p : ℕ} (hp : Nat.Prime p) {z : ℤ} :
    padicValInt p z = z.natAbs.factorization p := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [padicValInt, Nat.factorization_def _ hp]

private lemma padicValNat_eq_factorization' {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    padicValNat p n = n.factorization p :=
  Nat.padicValNat_def.trans (Nat.factorization_def n hp).symm

private lemma padMin_zero_of_coprime {p : ℕ} [hp : Fact (Nat.Prime p)]
    {X Y : ℤ} (hX : X ≠ 0) (hY : Y ≠ 0) (hcop : X.natAbs.Coprime Y.natAbs)
    {r s : PadicAlgCl p} (hr : r ^ 2 = (X : PadicAlgCl p)) (hs : s ^ 2 = (Y : PadicAlgCl p)) :
    Shape.square.padMin r s = 0 := by
  have hVX : VExact p (r ^ 2) (padicValInt p X : ℝ) := hr ▸ VExact.intCast hX
  have hVY : VExact p (s ^ 2) (padicValInt p Y : ℝ) := hs ▸ VExact.intCast hY
  have hVr : padVal r = (padicValInt p X : ℝ) / 2 := (VExact.of_pow hVX (by decide)).padVal
  have hVs : padVal s = (padicValInt p Y : ℝ) / 2 := (VExact.of_pow hVY (by decide)).padVal
  simp only [Shape.padMin, Shape.n, hVr, hVs]
  norm_num
  have hx0 : 0 ≤ (padicValInt p X : ℝ) := Nat.cast_nonneg _
  have hy0 : 0 ≤ (padicValInt p Y : ℝ) := Nat.cast_nonneg _
  have hor : padicValInt p X = 0 ∨ padicValInt p Y = 0 := by
    rw [padicValInt, padicValInt]
    by_cases hdx : p ∣ X.natAbs
    · right
      have hdy : ¬ p ∣ Y.natAbs := fun h => hp.out.not_dvd_one (hcop ▸ Nat.dvd_gcd hdx h)
      exact padicValNat.eq_zero_of_not_dvd hdy
    · left
      exact padicValNat.eq_zero_of_not_dvd hdx
  rcases hor with hx | hy
  · rw [hx]; simp [div_nonneg hy0 (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [hy]; simp [div_nonneg hx0 (by norm_num : (0 : ℝ) ≤ 2)]

private lemma local_inactive_odd {p : Nat.Primes} (hp2 : (p : ℕ) ≠ 2) {q : ℝ}
    {X Y : ℤ} (hX : X ≠ 0) (hY : Y ≠ 0) (hcop : X.natAbs.Coprime Y.natAbs)
    (fX : Full 4 X.natAbs) (fY : Full 4 Y.natAbs)
    {x : PadicAlgCl (p : ℕ)} (hx : x ^ 2 = (X : PadicAlgCl (p : ℕ)) / (Y : PadicAlgCl (p : ℕ))) :
    Shape.square.Local p q x 0 ∧ Shape.square.Local p q (-x) 0 := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
  have hV2 : VExact (p : ℕ) ((2 : ℕ) : PadicAlgCl (p : ℕ)) 0 := by
    simpa [hp2] using (VExact.two (p := (p : ℕ)))
  have mk_pair : ∀ {m D : ℝ}, JExact x m (m - D) → 0 ≤ D →
      (0 : ℝ) ≤ -D + |m| / 2 →
      Shape.square.Local p q x 0 ∧ Shape.square.Local p q (-x) 0 := by
    intro m D hJ hD hgain
    have hside : (0 : ℝ) ≤ min (-Shape.square.vd (p : ℕ))
        (Shape.square.vd (p : ℕ) - Shape.square.wild (p : ℕ) - D + |m| / (Shape.square.n : ℝ)) := by
      simp [Shape.vd, Shape.wild, Shape.n, hp2]
      linarith
    exact ⟨Shape.Local.inactive hJ hD hside, Shape.Local.inactive hJ.neg hD hside⟩
  by_cases hdx : (p : ℕ) ∣ X.natAbs
  · have hdy : ¬ (p : ℕ) ∣ Y.natAbs := fun h => p.prop.not_dvd_one (hcop ▸ Nat.dvd_gcd hdx h)
    have hvy : padicValInt (p : ℕ) Y = 0 := by
      rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hdy
    have hvx4 : 4 ≤ padicValInt (p : ℕ) X := by
      rw [padicValInt_eq_factorization p.prop]; exact fX p.val p.prop hdx
    have hJX : JExact (X : PadicAlgCl (p : ℕ)) (padicValInt (p : ℕ) X)
        ((padicValInt (p : ℕ) X : ℝ) - 1) := JExact.intCast hX
    have hJY : JExact (Y : PadicAlgCl (p : ℕ)) 0 (0 - 1) := by
      simpa [hvy] using JExact.intCast (p := (p : ℕ)) hY
    have hJsq : JExact (x ^ 2) (padicValInt (p : ℕ) X) ((padicValInt (p : ℕ) X : ℝ) - 1) := by
      rw [hx]; simpa using hJX.div_loss hJY
    have hJx : JExact x ((padicValInt (p : ℕ) X : ℝ) / 2)
        ((padicValInt (p : ℕ) X : ℝ) / 2 - 1) := by
      simpa using hJsq.of_pow hV2
    apply mk_pair hJx (by norm_num)
    have hvx_r : (4 : ℝ) ≤ padicValInt (p : ℕ) X := by exact_mod_cast hvx4
    rw [abs_of_nonneg (by linarith)]
    linarith
  · by_cases hdy : (p : ℕ) ∣ Y.natAbs
    · have hvx : padicValInt (p : ℕ) X = 0 := by
        rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hdx
      have hvy4 : 4 ≤ padicValInt (p : ℕ) Y := by
        rw [padicValInt_eq_factorization p.prop]; exact fY p.val p.prop hdy
      have hJX : JExact (X : PadicAlgCl (p : ℕ)) 0 (0 - 1) := by
        simpa [hvx] using JExact.intCast (p := (p : ℕ)) hX
      have hJY : JExact (Y : PadicAlgCl (p : ℕ)) (padicValInt (p : ℕ) Y)
          ((padicValInt (p : ℕ) Y : ℝ) - 1) := JExact.intCast hY
      have hJsq : JExact (x ^ 2) (-(padicValInt (p : ℕ) Y : ℝ))
          (-(padicValInt (p : ℕ) Y : ℝ) - 1) := by
        rw [hx]; simpa using hJX.div_loss hJY
      have hJx : JExact x ((-(padicValInt (p : ℕ) Y : ℝ)) / 2)
          ((-(padicValInt (p : ℕ) Y : ℝ)) / 2 - 1) := by
        simpa using hJsq.of_pow hV2
      apply mk_pair hJx (by norm_num)
      have hvy_r : (4 : ℝ) ≤ padicValInt (p : ℕ) Y := by exact_mod_cast hvy4
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hvx : padicValInt (p : ℕ) X = 0 := by
        rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hdx
      have hvy : padicValInt (p : ℕ) Y = 0 := by
        rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hdy
      have hJX : JExact (X : PadicAlgCl (p : ℕ)) 0 (0 - 0) := by
        refine ⟨by simpa [hvx] using VExact.intCast (p := (p : ℕ)) hX, ?_⟩
        simpa using (JBound.intCast (p := (p : ℕ)) X).der
      have hJY : JExact (Y : PadicAlgCl (p : ℕ)) 0 (0 - 0) := by
        refine ⟨by simpa [hvy] using VExact.intCast (p := (p : ℕ)) hY, ?_⟩
        simpa using (JBound.intCast (p := (p : ℕ)) Y).der
      have hJsq : JExact (x ^ 2) 0 (0 - 0) := by
        rw [hx]; simpa using hJX.div_loss hJY
      have hJx : JExact x 0 (0 - 0) := by
        simpa using hJsq.of_pow hV2
      exact mk_pair hJx le_rfl (by simp)

private lemma local_inactive_two {p : Nat.Primes} (hp2 : (p : ℕ) = 2) {q : ℝ}
    {X Y : ℤ} {T : ℕ} (hXY : X - Y = T) (hTodd : ¬ 2 ∣ T)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hcop : X.natAbs.Coprime Y.natAbs)
    (fX : Full 4 X.natAbs) (fY : Full 4 Y.natAbs)
    {x : PadicAlgCl (p : ℕ)} (hx : x ^ 2 = (X : PadicAlgCl (p : ℕ)) / (Y : PadicAlgCl (p : ℕ))) :
    Shape.square.Local p q x (-1) ∧ Shape.square.Local p q (-x) (-1) := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
  have hV2 : VExact (p : ℕ) ((2 : ℕ) : PadicAlgCl (p : ℕ)) 1 := by
    simpa [hp2] using (VExact.two (p := (p : ℕ)))
  have hJX : JExact (X : PadicAlgCl (p : ℕ)) (padicValInt (p : ℕ) X)
      ((padicValInt (p : ℕ) X : ℝ) - 1) := JExact.intCast hX
  have hJY : JExact (Y : PadicAlgCl (p : ℕ)) (padicValInt (p : ℕ) Y)
      ((padicValInt (p : ℕ) Y : ℝ) - 1) := JExact.intCast hY
  have hJsq : JExact (x ^ 2) ((padicValInt (p : ℕ) X : ℝ) - padicValInt (p : ℕ) Y)
      (((padicValInt (p : ℕ) X : ℝ) - padicValInt (p : ℕ) Y) - 1) := by
    rw [hx]; exact hJX.div_loss hJY
  have hJx : JExact x (((padicValInt (p : ℕ) X : ℝ) - padicValInt (p : ℕ) Y) / 2)
      ((((padicValInt (p : ℕ) X : ℝ) - padicValInt (p : ℕ) Y) / 2) - 2) := by
    have h := hJsq.of_pow hV2
    rw [show (((padicValInt (p : ℕ) X : ℝ) - padicValInt (p : ℕ) Y) / ((2 : ℕ) : ℝ) - 1 - 1) =
        (((padicValInt (p : ℕ) X : ℝ) - padicValInt (p : ℕ) Y) / 2) - 2 by push_cast; ring,
      Nat.cast_ofNat] at h
    exact h
  have habs : (4 : ℝ) ≤ |(padicValInt (p : ℕ) X : ℝ) - padicValInt (p : ℕ) Y| := by
    have hpar : 2 ∣ X.natAbs ∨ 2 ∣ Y.natAbs := by omega
    rcases hpar with h2x | h2y
    · have h2y : ¬ 2 ∣ Y.natAbs := fun h => Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd h2x h)
      have hvx4 : 4 ≤ padicValInt (p : ℕ) X := by
        rw [padicValInt_eq_factorization p.prop, hp2]; exact fX 2 Nat.prime_two h2x
      have hvy0 : padicValInt (p : ℕ) Y = 0 := by
        rw [padicValInt, hp2]; exact padicValNat.eq_zero_of_not_dvd h2y
      have hvx_r : (4 : ℝ) ≤ padicValInt (p : ℕ) X := by exact_mod_cast hvx4
      rw [hvy0, Nat.cast_zero, sub_zero, abs_of_nonneg (by linarith)]
      exact hvx_r
    · have h2x : ¬ 2 ∣ X.natAbs := fun h => Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd h h2y)
      have hvy4 : 4 ≤ padicValInt (p : ℕ) Y := by
        rw [padicValInt_eq_factorization p.prop, hp2]; exact fY 2 Nat.prime_two h2y
      have hvx0 : padicValInt (p : ℕ) X = 0 := by
        rw [padicValInt, hp2]; exact padicValNat.eq_zero_of_not_dvd h2x
      have hvy_r : (4 : ℝ) ≤ padicValInt (p : ℕ) Y := by exact_mod_cast hvy4
      rw [hvx0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      exact hvy_r
  have hside : (-1 : ℝ) ≤ min (-Shape.square.vd (p : ℕ))
      (Shape.square.vd (p : ℕ) - Shape.square.wild (p : ℕ) - 2 +
        |((padicValInt (p : ℕ) X : ℝ) - padicValInt (p : ℕ) Y) / 2| / (Shape.square.n : ℝ)) := by
    simp only [Shape.vd, Shape.wild, Shape.n, hp2, ↓reduceIte, le_min_iff, abs_div]
    rw [hp2] at habs
    norm_num
    linarith
  exact ⟨Shape.Local.inactive hJx (by norm_num) hside,
    Shape.Local.inactive hJx.neg (by norm_num) hside⟩

private lemma local_active_odd {p : Nat.Primes} (hp2 : (p : ℕ) ≠ 2) {q : ℝ}
    {X Y : ℤ} {T : ℕ} (hT : 0 < T) (hXY : X - Y = T) (hY : Y ≠ 0)
    (hcop : X.natAbs.Coprime Y.natAbs) (hm4 : 4 ≤ T.factorization (p : ℕ))
    {x : PadicAlgCl (p : ℕ)} (hx : x ^ 2 = (X : PadicAlgCl (p : ℕ)) / (Y : PadicAlgCl (p : ℕ))) :
    ∃ a b, Shape.square.Local p q x a ∧ Shape.square.Local p q (-x) b ∧
      2 * (oddRate q (T.factorization (p : ℕ)) * (T.factorization (p : ℕ) : ℝ)) ≤ a + b := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
  set m := T.factorization (p : ℕ)
  have hm_r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hm_pos : (0 : ℝ) < m := by linarith
  have hpdT : (p : ℕ) ∣ T := Nat.dvd_of_factorization_pos (by omega)
  have hpndY : ¬ (p : ℕ) ∣ Y.natAbs := by
    intro hdy
    have hdy' : ((p : ℕ) : ℤ) ∣ Y := Int.natCast_dvd.mpr hdy
    have hdT' : ((p : ℕ) : ℤ) ∣ (T : ℤ) := Int.natCast_dvd_natCast.mpr hpdT
    have hdx' : ((p : ℕ) : ℤ) ∣ X := by
      have : X = (T : ℤ) + Y := by omega
      rw [this]; exact dvd_add hdT' hdy'
    exact p.prop.not_dvd_one (hcop ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hdx') hdy)
  have hJT : JExact (T : PadicAlgCl (p : ℕ)) (m : ℝ) ((m : ℝ) - 1) := by
    simpa [m, padicValNat_eq_factorization' p.prop] using JExact.natCast (p := (p : ℕ)) hT.ne'
  have hJY : JExact (Y : PadicAlgCl (p : ℕ)) 0 (0 - 1) := by
    have hvy : padicValInt (p : ℕ) Y = 0 := by
      rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hpndY
    simpa [hvy] using JExact.intCast (p := (p : ℕ)) hY
  have hYne : (Y : PadicAlgCl (p : ℕ)) ≠ 0 := by exact_mod_cast hY
  have hdiff : x ^ 2 - 1 = (T : PadicAlgCl (p : ℕ)) / (Y : PadicAlgCl (p : ℕ)) := by
    rw [hx, div_sub_one hYne]
    congr 1
    exact_mod_cast hXY
  have hJsq : JExact (x ^ 2 - 1) (m : ℝ) ((m : ℝ) - 1) := by
    rw [hdiff]; simpa using hJT.div_loss hJY
  have hV2 : VExact (p : ℕ) (2 : PadicAlgCl (p : ℕ)) 0 := by
    simpa [hp2] using (VExact.two (p := (p : ℕ)))
  have hpeel := hJsq.peel_sq_one hV2 (by linarith) (by linarith)
  have mk_from_one : ∀ {z : PadicAlgCl (p : ℕ)}, JExact (z - 1) (m : ℝ) ((m : ℝ) - 1) →
      Shape.square.Local p q z ((m : ℝ) * Shape.score q 0 1 (((m : ℝ) - 1) / m)) ∧
      Shape.square.Local p q (-z) ((m : ℝ) * Shape.score q (Real.log 2 / 2) 1 (((m : ℝ) - 1) / m)) := by
    intro z hz
    have hzb : JBound (z - Shape.ε true) (m : ℝ) ((m : ℝ) - 1) := by
      simpa [Shape.ε] using hz.bound
    have hnzb : JBound (-z - Shape.ε false) (m : ℝ) ((m : ℝ) - 1) := by
      have : -z - Shape.ε false = -(z - 1) := by simp [Shape.ε]; ring
      rw [this]; exact hz.neg.bound
    have hd0 : (0 : ℝ) ≤ ((m : ℝ) - 1) / m := div_nonneg (by linarith) hm_pos.le
    have hd1 : ((m : ℝ) - 1) / m ≤ 1 := by rw [div_le_one hm_pos]; linarith
    have htd : (m : ℝ) * (((m : ℝ) - 1) / m) = (m : ℝ) - 1 := mul_div_cancel₀ _ hm_pos.ne'
    constructor
    · refine Shape.Local.scaled true (m : ℝ) (((m : ℝ) - 1) / m)
        (Shape.score q 0 1 (((m : ℝ) - 1) / m)) hzb ?_ hm_pos.le hd0 hd1 ?_ ?_ ?_ ?_
      all_goals simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.weightLog, Shape.n, hp2, htd]
      linarith
    · refine Shape.Local.scaled false (m : ℝ) (((m : ℝ) - 1) / m)
        (Shape.score q (Real.log 2 / 2) 1 (((m : ℝ) - 1) / m)) hnzb ?_ hm_pos.le hd0 hd1 ?_ ?_ ?_ ?_
      all_goals simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.weightLog, Shape.n, hp2, htd]
      linarith
  rcases hpeel with ⟨hxm, _⟩ | ⟨hxp, _⟩
  · have ⟨h1, h2⟩ := mk_from_one (z := x) (by simpa using hxm)
    exact ⟨_, _, h1, h2, by unfold oddRate; linarith⟩
  · have hnx : JExact (-x - 1) (m : ℝ) ((m : ℝ) - 1) := by
      have : -x - 1 = -(x + 1) := by ring
      rw [this]; simpa using hxp.neg
    have ⟨h1, h2⟩ := mk_from_one hnx
    rw [neg_neg] at h2
    exact ⟨_, _, h2, h1, by unfold oddRate; linarith⟩

private lemma local_active_two {p : Nat.Primes} (hp2 : (p : ℕ) = 2) {q : ℝ}
    {X Y : ℤ} {T : ℕ} (hT : 0 < T) (hXY : X - Y = T) (hY : Y ≠ 0)
    (hcop : X.natAbs.Coprime Y.natAbs) (hm4 : 4 ≤ T.factorization (p : ℕ))
    {x : PadicAlgCl (p : ℕ)} (hx : x ^ 2 = (X : PadicAlgCl (p : ℕ)) / (Y : PadicAlgCl (p : ℕ))) :
    ∃ a b, Shape.square.Local p q x a ∧ Shape.square.Local p q (-x) b ∧
      2 * twoGain q (T.factorization (p : ℕ)) ≤ a + b := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
  set m := T.factorization (p : ℕ)
  have hm_r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hpdT : (p : ℕ) ∣ T := Nat.dvd_of_factorization_pos (by omega)
  have hpndY : ¬ (p : ℕ) ∣ Y.natAbs := by
    intro hdy
    have hdy' : ((p : ℕ) : ℤ) ∣ Y := Int.natCast_dvd.mpr hdy
    have hdT' : ((p : ℕ) : ℤ) ∣ (T : ℤ) := Int.natCast_dvd_natCast.mpr hpdT
    have hdx' : ((p : ℕ) : ℤ) ∣ X := by
      have : X = (T : ℤ) + Y := by omega
      rw [this]; exact dvd_add hdT' hdy'
    exact p.prop.not_dvd_one (hcop ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hdx') hdy)
  have hJT : JExact (T : PadicAlgCl (p : ℕ)) (m : ℝ) ((m : ℝ) - 1) := by
    simpa [m, padicValNat_eq_factorization' p.prop] using JExact.natCast (p := (p : ℕ)) hT.ne'
  have hJY : JExact (Y : PadicAlgCl (p : ℕ)) 0 (0 - 1) := by
    have hvy : padicValInt (p : ℕ) Y = 0 := by
      rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hpndY
    simpa [hvy] using JExact.intCast (p := (p : ℕ)) hY
  have hYne : (Y : PadicAlgCl (p : ℕ)) ≠ 0 := by exact_mod_cast hY
  have hdiff : x ^ 2 - 1 = (T : PadicAlgCl (p : ℕ)) / (Y : PadicAlgCl (p : ℕ)) := by
    rw [hx, div_sub_one hYne]
    congr 1
    exact_mod_cast hXY
  have hJsq : JExact (x ^ 2 - 1) (m : ℝ) ((m : ℝ) - 1) := by
    rw [hdiff]; simpa using hJT.div_loss hJY
  have hV2 : VExact (p : ℕ) (2 : PadicAlgCl (p : ℕ)) 1 := by
    simpa [hp2] using (VExact.two (p := (p : ℕ)))
  have hpeel := hJsq.peel_sq_one hV2 (by linarith) (by linarith)
  have mk_from_one : ∀ {z : PadicAlgCl (p : ℕ)},
      JExact (z - 1) ((m : ℝ) - 1) ((m : ℝ) - 1 - 1) →
      ∃ a b, Shape.square.Local p q z a ∧ Shape.square.Local p q (-z) b ∧
        2 * twoGain q m ≤ a + b := by
    intro z hz
    have hzb : JBound (z - Shape.ε true) ((m : ℝ) - 1) ((m : ℝ) - 1 - 1) := by
      simpa [Shape.ε] using hz.bound
    have hnzb : JBound (-z - Shape.ε false) ((m : ℝ) - 1) ((m : ℝ) - 1 - 1) := by
      have : -z - Shape.ε false = -(z - 1) := by simp [Shape.ε]; ring
      rw [this]; exact hz.neg.bound
    have hlong : Shape.square.Local p q (-z)
        (1 + Shape.score q (Real.log 2 / 2) ((m : ℝ) - 2) ((m : ℝ) - 3)) := by
      refine Shape.Local.active false ((m : ℝ) - 2) ((m : ℝ) - 3) hnzb ?_ ?_ ?_ ?_ ?_ ?_
      all_goals try simp only [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.weightLog, Shape.n, hp2, ↓reduceIte, Bool.false_eq_true]
      all_goals linarith
    have hnot3 : ¬ m ≤ 3 := by omega
    by_cases hm_eq4 : m = 4
    · have hshort : Shape.square.Local p q z 2 := by
        refine Shape.Local.light true hzb ?_ ?_
        all_goals simp only [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.n, hp2, hm_eq4, ↓reduceIte]
        all_goals norm_num
      refine ⟨2, 1 + Shape.score q (Real.log 2 / 2) 2 1, hshort, ?_, ?_⟩
      · simp only [hm_eq4, Nat.cast_ofNat] at hlong; norm_num at hlong; exact hlong
      · simp [twoGain, hm_eq4]; linarith
    · have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
      have hshort : Shape.square.Local p q z
          (2 + Shape.score q 0 ((m : ℝ) - 3) ((m : ℝ) - 4)) := by
        refine Shape.Local.active true ((m : ℝ) - 3) ((m : ℝ) - 4) hzb ?_ ?_ ?_ ?_ ?_ ?_
        all_goals try simp only [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.weightLog, Shape.n, hp2, ↓reduceIte]
        all_goals linarith
      refine ⟨_, _, hshort, hlong, ?_⟩
      simp [twoGain, hnot3, hm_eq4]; linarith
  rcases hpeel with ⟨hxm, _⟩ | ⟨hxp, _⟩
  · exact mk_from_one hxm
  · have hnx : JExact (-x - 1) ((m : ℝ) - 1) ((m : ℝ) - 1 - 1) := by
      have : -x - 1 = -(x + 1) := by ring
      rw [this]; exact hxp.neg
    obtain ⟨a, b, ha, hb, hsum⟩ := mk_from_one hnx
    rw [neg_neg] at hb
    exact ⟨b, a, hb, ha, by linarith⟩

/-! ### Global Master Inequality -/

/-- **Unconditional sharp `Shape.square` master inequality.**
Applies to any `q > 1` and any coprime signed `Full 4` relation `X - Y = T` (`T > 0`)
satisfying the standard `A ≥ 9` height floor `9 ≤ log (√|X| + √|Y|)`. -/
theorem sharp_square_master {q : ℝ} (hq : 1 < q)
    {X Y : ℤ} {T : ℕ} (hT : 0 < T) (hXY : X - Y = T)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hcop : X.natAbs.Coprime Y.natAbs)
    (fX : Full 4 X.natAbs) (fY : Full 4 Y.natAbs) (fT : Full 4 T)
    (hbig : 9 ≤ Real.log (Real.sqrt (X.natAbs : ℝ) + Real.sqrt (Y.natAbs : ℝ))) :
    (∑ p ∈ T.primeFactors.erase 2,
        oddRate q (T.factorization p) * (T.factorization p : ℝ) * Real.log (p : ℝ))
      + twoGain q (T.factorization 2) * Real.log 2
      ≤ Real.log (Real.sqrt (X.natAbs : ℝ) + Real.sqrt (Y.natAbs : ℝ))
        + Real.log 2 + max 0 (Real.log 4 + Cyclic.budget q) := by
  obtain ⟨w, hw⟩ := Shape.square.exists_root Qbar
  obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_pow_nat_eq (X : Qbar) (n := 2) (by decide)
  obtain ⟨s0, hs0⟩ := IsAlgClosed.exists_pow_nat_eq (Y : Qbar) (n := 2) (by decide)
  have hX' : (X : Qbar) ≠ 0 := by exact_mod_cast hX
  have hY' : (Y : Qbar) ≠ 0 := by exact_mod_cast hY
  have hXYne : (X : Qbar) ≠ (Y : Qbar) := by
    intro h
    have : X = Y := by exact_mod_cast h
    omega
  have hr0ne : r0 ≠ 0 := fun h => hX' (by rw [← hr0, h]; norm_num)
  have hs0ne : s0 ≠ 0 := fun h => hY' (by rw [← hs0, h]; norm_num)
  set u : Qbar := r0 / s0
  have hu2 : u ^ 2 = (X : Qbar) / (Y : Qbar) := by simp [u, div_pow, hr0, hs0]
  have hune : u ≠ 0 := div_ne_zero hr0ne hs0ne
  set R : Finset Qbar := {u, -u, u⁻¹, -(u⁻¹)}
  have hR_stab : inverseStable w R := by
    intro t ht σ
    have hsu2 : (σ u) ^ 2 = u ^ 2 := by
      rw [← map_pow, hu2, map_div₀, map_intCast, map_intCast]
    have hsu : σ u = u ∨ σ u = -u := sq_eq_sq_iff_eq_or_eq_neg.mp hsu2
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases ht with rfl | rfl | rfl | rfl <;> rcases hsu with hs | hs <;> simp [hs]
  have hR_good : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    intro t ht
    have hsq_bad : ∀ z : Qbar, (z ^ 2 = (X : Qbar) / (Y : Qbar) ∨ z ^ 2 = (Y : Qbar) / (X : Qbar)) →
        z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
      intro z hz
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; norm_num at hz
        rcases hz with h | h
        · exact div_ne_zero hX' hY' h.symm
        · exact div_ne_zero hY' hX' h.symm
      · rintro rfl; norm_num at hz
        rcases hz with h | h
        · exact hXYne (by simpa using (div_eq_iff hY').mp h.symm)
        · exact hXYne (Eq.symm (by simpa using (div_eq_iff hX').mp h.symm))
      · rintro rfl; norm_num at hz
        rcases hz with h | h
        · exact hXYne (by simpa using (div_eq_iff hY').mp h.symm)
        · exact hXYne (Eq.symm (by simpa using (div_eq_iff hX').mp h.symm))
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hsq_bad u (Or.inl hu2)
    · exact hsq_bad (-u) (Or.inl (by simpa using hu2))
    · exact hsq_bad u⁻¹ (Or.inr (by rw [inv_pow, hu2, inv_div]))
    · exact hsq_bad (-u⁻¹) (Or.inr (by rw [neg_sq, inv_pow, hu2, inv_div]))
  let aa : Bool → Qbar := fun i => bif i then r0 else -r0
  let bb : Bool → Qbar := fun _ => s0
  have hmem : ∀ i : Bool, aa i / bb i ∈ R := by
    intro i; cases i <;> simp [aa, bb, R, u, neg_div]
  let g : Nat.Primes → ℝ := fun p =>
    (if (p : ℕ) ∈ T.primeFactors.erase 2
      then oddRate q (T.factorization (p : ℕ)) * (T.factorization (p : ℕ) : ℝ) else 0)
    + (if (p : ℕ) = 2 then twoGain q (T.factorization 2) else 0)
  have hg_sum : HasPrimeSum g
      ((∑ p ∈ T.primeFactors.erase 2,
          oddRate q (T.factorization p) * (T.factorization p : ℝ) * Real.log (p : ℝ))
        + twoGain q (T.factorization 2) * Real.log (2 : ℝ)) := by
    have h1 := hasPrimeSum_finset (T.primeFactors.erase 2)
      (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
      (fun p => oddRate q (T.factorization p) * (T.factorization p : ℝ))
    have h2 := HasPrimeSum.single Nat.prime_two (twoGain q (T.factorization 2))
    simpa [g] using h1.add h2
  set A : ℝ := Real.log (Real.sqrt (X.natAbs : ℝ) + Real.sqrt (Y.natAbs : ℝ))
  have hA : ∀ (i : Bool) (σ : Qbar →+* ℂ),
      Real.log (‖σ (aa i)‖ ^ (2 / (Shape.square.n : ℝ)) +
        ‖σ (bb i)‖ ^ (2 / (Shape.square.n : ℝ))) ≤ A := by
    intro i σ
    have ha_norm : ‖σ (aa i)‖ = Real.sqrt (X.natAbs : ℝ) := by
      have hsq : ‖σ (aa i)‖ ^ 2 = (X.natAbs : ℝ) := by
        rw [← norm_pow, ← map_pow]
        have : (aa i) ^ 2 = (X : Qbar) := by cases i <;> simp [aa, hr0]
        rw [this, map_intCast, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact Int.cast_natCast _
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hb_norm : ‖σ (bb i)‖ = Real.sqrt (Y.natAbs : ℝ) := by
      have hsq : ‖σ (bb i)‖ ^ 2 = (Y.natAbs : ℝ) := by
        rw [← norm_pow, ← map_pow, show (bb i) ^ 2 = (Y : Qbar) from hs0, map_intCast,
          Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact Int.cast_natCast _
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    simp [Shape.n, ha_norm, hb_norm, A]
  have hloc : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl (p : ℕ)),
      ∃ d : Bool → ℝ,
        (∀ i, Shape.square.Local p q (σ (aa i) / σ (bb i)) (d i) ∧
          Shape.square.padMin (σ (aa i)) (σ (bb i)) ≤ 0) ∧
        (Fintype.card Bool : ℝ) * g p ≤ ∑ i, (d i + Shape.square.padMin (σ (aa i)) (σ (bb i))) := by
    intro p σ
    have : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
    have hpad : ∀ i : Bool, Shape.square.padMin (σ (aa i)) (σ (bb i)) = 0 := by
      intro i
      apply padMin_zero_of_coprime hX hY hcop
      · rw [← map_pow]; cases i <;> simp [aa, hr0]
      · rw [← map_pow, show (bb i) ^ 2 = (Y : Qbar) from hs0, map_intCast]
    set x : PadicAlgCl (p : ℕ) := σ r0 / σ s0
    have hx : x ^ 2 = (X : PadicAlgCl (p : ℕ)) / (Y : PadicAlgCl (p : ℕ)) := by
      rw [show x = σ u from (map_div₀ σ r0 s0).symm, ← map_pow, hu2, map_div₀, map_intCast, map_intCast]
    have hpair : ∃ v₁ v₂ : ℝ, Shape.square.Local p q x v₁ ∧ Shape.square.Local p q (-x) v₂ ∧
        2 * g p ≤ v₁ + v₂ := by
      by_cases hp2 : (p : ℕ) = 2
      · by_cases hd2 : 2 ∣ T
        · have hm4 : 4 ≤ T.factorization (p : ℕ) := by rw [hp2]; exact fT 2 Nat.prime_two hd2
          obtain ⟨v₁, v₂, h1, h2, hs⟩ := local_active_two hp2 hT hXY hY hcop hm4 hx
          refine ⟨v₁, v₂, h1, h2, ?_⟩
          have hg_eq : g p = twoGain q (T.factorization 2) := by simp [g, hp2]
          rw [hg_eq]; simpa [hp2] using hs
        · have ⟨h1, h2⟩ := local_inactive_two (q := q) hp2 hXY hd2 hX hY hcop fX fY hx
          have hv0 : T.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hd2
          refine ⟨-1, -1, h1, h2, ?_⟩
          have hg_eq : g p = -1 := by simp [g, hp2, hv0, twoGain]
          rw [hg_eq]; norm_num
      · by_cases hdp : (p : ℕ) ∣ T
        · have hm4 : 4 ≤ T.factorization (p : ℕ) := fT p.val p.prop hdp
          obtain ⟨v₁, v₂, h1, h2, hs⟩ := local_active_odd hp2 hT hXY hY hcop hm4 hx
          have hg_eq : g p = oddRate q (T.factorization (p : ℕ)) * (T.factorization (p : ℕ) : ℝ) := by
            simp [g, hp2, p.prop, hdp, hT.ne']
          refine ⟨v₁, v₂, h1, h2, ?_⟩
          rw [hg_eq]; exact hs
        · have ⟨h1, h2⟩ := local_inactive_odd (q := q) hp2 hX hY hcop fX fY hx
          have hg_eq : g p = 0 := by simp [g, hp2, hdp]
          refine ⟨0, 0, h1, h2, ?_⟩
          rw [hg_eq]; norm_num
    obtain ⟨v₁, v₂, h1, h2, hs⟩ := hpair
    refine ⟨fun i => bif i then v₁ else v₂, ?_, ?_⟩
    · intro i
      refine ⟨?_, (hpad i).le⟩
      cases i
      · simp only [aa, bb, Bool.cond_false, map_neg, neg_div]; exact h2
      · simp only [aa, bb, Bool.cond_true]; exact h1
    · simp only [hpad, add_zero, Fintype.card_bool, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Nat.cast_ofNat]
      linarith
  have hcap : HasPrimeSum (fun _ : Nat.Primes => (0 : ℝ)) 0 := HasPrimeSum.zero
  have hglob := cyclic_global Shape.square w R aa bb q A g (fun _ => 0)
    hw hR_stab hR_good hmem hq hg_sum.fin hcap.fin hA hloc (by simpa [hcap.eq] using hbig)
  rw [hg_sum.eq] at hglob
  have hcard_le : (R.card : ℝ) ≤ 4 := by
    have : R.card ≤ 4 := by
      simp only [R]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    exact_mod_cast this
  have hcard_pos : (0 : ℝ) < (R.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨u, by simp [R]⟩
  have hlog_card : Real.log ((Shape.square.n : ℝ) * (R.card : ℝ) / 2) ≤ Real.log 4 := by
    simp only [Shape.n, Nat.cast_ofNat]
    have : (2 : ℝ) * (R.card : ℝ) / 2 = (R.card : ℝ) := by ring
    rw [this]
    exact Real.log_le_log hcard_pos hcard_le
  have hdelta : Shape.square.delta = Real.log 2 := by
    simp [Shape.delta, Shape.e]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : max 0 (Real.log ((Shape.square.n : ℝ) * (R.card : ℝ) / 2) + Cyclic.budget q) ≤
      max 0 (Real.log 4 + Cyclic.budget q) := max_le_max_left 0 (by linarith)
  exact hglob.trans (by rw [hdelta]; linarith)

/-! ### Sum and difference specializations for `a + b = c` -/

theorem nine_le_log_of_pow42 {c : ℕ} (hc : 2 ^ 42 ≤ c) :
    (9 : ℝ) ≤ Real.log (Real.sqrt (c : ℝ)) := by
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hge : (2 : ℝ) ^ 42 ≤ (c : ℝ) := by exact_mod_cast hc
  have hsq : (2 : ℝ) ^ 21 ≤ Real.sqrt (c : ℝ) := by
    rw [Real.le_sqrt (by positivity) hc_pos.le]
    linarith [show ((2 : ℝ) ^ 21) ^ 2 = (2 : ℝ) ^ 42 by norm_num]
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he9 : Real.exp 9 ≤ Real.sqrt (c : ℝ) := by
    have : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he 9).trans (by linarith [show (3 : ℝ) ^ 9 ≤ (2 : ℝ) ^ 21 by norm_num])
  rw [← Real.log_exp 9]
  exact Real.log_le_log (Real.exp_pos 9) he9

/-- Specialization of `sharp_square_master` to `a + b = c` (`T = c, X = a, Y = -b`). -/
theorem sharp_sum_master {q : ℝ} (hq : 1 < q) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hc42 : 2 ^ 42 ≤ c) :
    (∑ p ∈ c.primeFactors.erase 2,
        oddRate q (c.factorization p) * (c.factorization p : ℝ) * Real.log (p : ℝ))
      + twoGain q (c.factorization 2) * Real.log 2
      ≤ Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))
        + Real.log 2 + max 0 (Real.log 4 + Cyclic.budget q) := by
  have hsum_sq : Real.sqrt (c : ℝ) ≤ Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hc_eq : (c : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast he.symm
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
      Real.sq_sqrt (Nat.cast_nonneg b : (0 : ℝ) ≤ b),
      Real.sqrt_nonneg (a : ℝ), Real.sqrt_nonneg (b : ℝ)]
  have hbig : (9 : ℝ) ≤ Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) :=
    (nine_le_log_of_pow42 hc42).trans (Real.log_le_log (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < c by omega))) hsum_sq)
  simpa using sharp_square_master hq (X := (a : ℤ)) (Y := -(b : ℤ)) (T := c)
    (by omega) (by omega) (by omega) (by omega)
    (by simpa using hab) (by simpa using fa) (by simpa using fb) fc (by simpa using hbig)

/-- Specialization of `sharp_square_master` to `c - b = a` (`T = a, X = c, Y = b`). -/
theorem sharp_diff_master {q : ℝ} (hq : 1 < q) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hc42 : 2 ^ 42 ≤ c) :
    (∑ p ∈ a.primeFactors.erase 2,
        oddRate q (a.factorization p) * (a.factorization p : ℝ) * Real.log (p : ℝ))
      + twoGain q (a.factorization 2) * Real.log 2
      ≤ Real.log (Real.sqrt (c : ℝ) + Real.sqrt (b : ℝ))
        + Real.log 2 + max 0 (Real.log 4 + Cyclic.budget q) := by
  have hcb : c.Coprime b := by
    rw [← he, Nat.coprime_add_self_left]; exact hab
  have hsum_sq : Real.sqrt (c : ℝ) ≤ Real.sqrt (c : ℝ) + Real.sqrt (b : ℝ) :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hbig : (9 : ℝ) ≤ Real.log (Real.sqrt (c : ℝ) + Real.sqrt (b : ℝ)) :=
    (nine_le_log_of_pow42 hc42).trans (Real.log_le_log (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < c by omega))) hsum_sq)
  simpa using sharp_square_master hq (X := (c : ℤ)) (Y := (b : ℤ)) (T := a)
    ha (by omega) (by omega) (by omega)
    (by simpa using hcb) (by simpa using fc) (by simpa using fb) fa (by simpa using hbig)

end JSP000780.SharpFiberFour
