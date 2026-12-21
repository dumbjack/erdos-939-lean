module
public import OAI.NumberTheory.Beal.Cyclic.FiberGlobal
public import OAI.NumberTheory.Beal.Cyclic.FiberLocal
public import OAI.NumberTheory.Beal.Cyclic.FiberNumbers
public import OAI.NumberTheory.Beal.Cyclic.Global
public import OAI.NumberTheory.Beal.Cyclic.Shape
public import OAI.NumberTheory.Beal.Cyclic.Score
public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
public import Erdos939.FourFullEffectiveBound
public import Erdos939.FinalAssembly
import Mathlib.Data.Nat.PadicValNat

@[expose] public section

open scoped Classical BigOperators
noncomputable section

namespace JSP000780.HigherFullBounds

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open JSP000780.Targets JSP000780.Assembly JSP000780.UnconditionalBounds

/-! ## Elementary helper lemmas -/

private lemma full_mono {r s n : ℕ} (hrs : r ≤ s) (h : JSP000780.Targets.Full s n) :
    JSP000780.Targets.Full r n :=
  fun p hp hdiv => le_trans hrs (h p hp hdiv)

private lemma padicValNat_eq_zero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) : padicValNat p n = 0 :=
  Nat.padicValNat_def.trans (multiplicity_eq_zero_of_not_dvd h)

private lemma nat_factorization_eq_padicValNat (n : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    n.factorization p = padicValNat p n :=
  (Nat.factorization_def n hp).trans Nat.padicValNat_def.symm

private lemma padicValNat_eq_zero_or_ge {r n p : ℕ} (hp : Nat.Prime p)
    (hf : JSP000780.Targets.Full r n) :
    padicValNat p n = 0 ∨ r ≤ padicValNat p n := by
  by_cases hdiv : p ∣ n
  · right
    have hfac := hf p hp hdiv
    rwa [nat_factorization_eq_padicValNat n hp] at hfac
  · left
    exact padicValNat_eq_zero_of_not_dvd hdiv

private lemma log_two_pow_lt_imp_lt {c k : ℕ} (hc : 0 < c)
    (h : Real.log (c : ℝ) < (k : ℝ) * Real.log 2) : c < 2 ^ k := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hpow : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlt : (c : ℝ) < ((2 ^ k : ℕ) : ℝ) :=
    (Real.log_lt_log_iff hc_pos (by positivity)).mp (hpow ▸ h)
  exact_mod_cast hlt

private lemma sqrt_ge_of_sq_le {q x : ℝ} (hq : 0 ≤ q) (h : q ^ 2 ≤ x) : q ≤ Real.sqrt x := by
  simpa [Real.sqrt_sq hq] using Real.sqrt_le_sqrt h

private lemma exp_neg_log_div_ge {q x : ℝ} {n : ℕ} (hn : n ≠ 0) (hq : 0 ≤ q) (hx : 0 < x)
    (h : q ^ n ≤ x⁻¹) : q ≤ Real.exp (-(Real.log x / (n : ℝ))) := by
  rw [← pow_le_pow_iff_left₀ hq (Real.exp_pos _).le hn, ← Real.exp_nat_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have heq : (n : ℝ) * -(Real.log x / (n : ℝ)) = -Real.log x := by field_simp
  rw [heq, Real.exp_neg, Real.exp_log hx]
  exact h

private lemma log_three_lt_10989 : Real.log 3 < 10989 / 10000 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 243 / 256 by norm_num)
  have h243 : (243 : ℝ) = 3 ^ (5 : ℕ) := by norm_num
  have h256 : (256 : ℝ) = 2 ^ (8 : ℕ) := by norm_num
  rw [Real.log_div (by norm_num) (by norm_num), h243, h256,
    Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

private lemma jExact_natCast_zero {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ}
    (hn : n ≠ 0) (hv : padicValNat p n = 0) :
    JExact ((n : ℕ) : PadicAlgCl p) 0 0 :=
  (JBound.natCast n).exact (by simpa [hv] using (JExact.natCast (p := p) hn).val)

/-! ## Part 1: Reusable `Fiber.four` bound for coprime `(Full 4, Full 4, Full M)` sums -/

private lemma fiber_pays_full_four {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ}
    (hn : 0 < n) (hf : JSP000780.Targets.Full 4 n) :
    Fiber.four.Pays ((n : ℕ) : PadicAlgCl p) ((padicValNat p n : ℕ) : ℝ) 0 := by
  have hp : Nat.Prime p := Fact.out
  have hne : n ≠ 0 := hn.ne'
  have hone : JExact ((n : ℕ) : PadicAlgCl p) (padicValNat p n : ℝ)
      ((padicValNat p n : ℝ) - 1) := JExact.natCast hne
  refine ⟨Nat.cast_nonneg _, hone, ?_⟩
  rcases padicValNat_eq_zero_or_ge hp hf with hv0 | hv4
  · simpa [hv0] using jExact_natCast_zero hne hv0
  · have hv4' : (4 : ℝ) ≤ (padicValNat p n : ℝ) := by exact_mod_cast hv4
    have hd : Fiber.four.d = 4 := by
      simp [Fiber.d, Fiber.k, Fiber.s, Shape.n]
      norm_num
    refine hone.mono ?_
    rw [hd]
    linarith

private lemma fiber_four_M_log_bound {M : ℕ} {j : ℝ}
    (hval : Fiber.four.Valid (M : ℝ) j)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (hc42 : 2 ^ 42 ≤ c)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full M c) :
    j * Real.log (c : ℝ) ≤ Real.log (c : ℝ) / 2 + Real.log 2 / 2 + 2.020 := by
  have hc_pos : 0 < c := by omega
  let X : PUnit → Qbar := fun _ => (a : Qbar)
  let Y : PUnit → Qbar := fun _ => -(b : Qbar)
  have hfam : Fiber.four.Family X Y := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _; exact Nat.cast_ne_zero.mpr ha.ne'
    · intro _; exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hb.ne')
    · intro _ hxy
      have hsum : ((a + b : ℕ) : Qbar) = 0 := by
        push_cast
        have : (a : Qbar) = -(b : Qbar) := hxy
        linear_combination this
      exact hc_pos.ne' (by simpa [he] using hsum)
    · intro h; cases h
    · intro σ _
      refine ⟨PUnit.unit, ?_⟩
      simp [X, Y, map_div₀, map_neg, map_natCast]
  let A : ℝ := Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hc_real_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hab_real : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast he
  have hs_pos : 0 < Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) := by
    have h1 : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ha)
    have h2 : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
    linarith
  have hsqrt_le : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≤ Real.sqrt (2 * (c : ℝ)) := by
    refine sqrt_ge_of_sq_le hs_pos.le ?_
    nlinarith [sq_nonneg (Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)),
      Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, hab_real]
  have hsqrt_ge : Real.sqrt (c : ℝ) ≤ Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨hs_pos.le, ?_⟩
    nlinarith [Real.sqrt_nonneg (a : ℝ), Real.sqrt_nonneg (b : ℝ),
      Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn, hab_real]
  have hA_lo : 9 ≤ A := by
    have hc42' : ((2 : ℝ) ^ (42 : ℕ)) ≤ (c : ℝ) := by exact_mod_cast hc42
    have hlogc : (42 : ℝ) * Real.log 2 ≤ Real.log (c : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hc42'
    have h1 : Real.log (Real.sqrt (c : ℝ)) ≤ A :=
      Real.log_le_log (Real.sqrt_pos.mpr hc_real_pos) hsqrt_ge
    rw [Real.log_sqrt hc_real_pos.le] at h1
    linarith [Real.log_two_gt_d9]
  have hA_hi : A ≤ Real.log (c : ℝ) / 2 + Real.log 2 / 2 := by
    calc
      A ≤ Real.log (Real.sqrt (2 * (c : ℝ))) := Real.log_le_log hs_pos hsqrt_le
      _ = Real.log (2 * (c : ℝ)) / 2 := Real.log_sqrt (by positivity)
      _ = (Real.log 2 + Real.log (c : ℝ)) / 2 := by
          rw [Real.log_mul (by norm_num) hc_real_pos.ne']
      _ = Real.log (c : ℝ) / 2 + Real.log 2 / 2 := by ring
  have hps : HasPrimeSum (fun p : Nat.Primes => j * (c.factorization (p : ℕ) : ℝ))
      (j * Real.log (c : ℝ)) :=
    (HasPrimeSum.factorization c).const_mul j
  have harch : ∀ (σ : Qbar →+* ℂ) (i : PUnit), Fiber.four.arch (σ (X i)) (σ (Y i)) ≤ A := by
    intro σ _
    simp only [Fiber.arch, X, Y, map_natCast, map_neg, norm_neg, Complex.norm_natCast, A,
      Real.sqrt_eq_rpow]
    exact le_of_eq (congrArg Real.log (by simp [Fiber.d, Fiber.k, Fiber.s, Shape.n]))
  have hloc : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl (p : ℕ)),
      ∃ u : PUnit → ℝ,
        (∀ i : PUnit, Fiber.four.Input (M : ℝ) j (σ (X i)) (σ (Y i)) (u i)) ∧
          (Fintype.card PUnit : ℝ) * (j * (c.factorization (p : ℕ) : ℝ)) ≤ ∑ i : PUnit, u i := by
    intro p σ
    have : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
    refine ⟨fun _ => j * (c.factorization (p : ℕ) : ℝ), ?_, by simp⟩
    intro _
    simp only [X, Y, map_natCast, map_neg]
    have hpa : Fiber.four.Pays ((a : ℕ) : PadicAlgCl (p : ℕ))
        ((padicValNat (p : ℕ) a : ℕ) : ℝ) 0 := fiber_pays_full_four ha fa
    have hpb : Fiber.four.Pays (-((b : ℕ) : PadicAlgCl (p : ℕ)))
        ((padicValNat (p : ℕ) b : ℕ) : ℝ) 0 := (fiber_pays_full_four hb fb).neg
    have hmin : min ((padicValNat (p : ℕ) a : ℕ) : ℝ)
        ((padicValNat (p : ℕ) b : ℕ) : ℝ) = 0 := by
      by_cases hda : (p : ℕ) ∣ a
      · have hdb : ¬ (p : ℕ) ∣ b := fun hdb =>
          p.prop.ne_one (Nat.eq_one_of_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hda hdb))
        simp [padicValNat_eq_zero_of_not_dvd hdb]
      · simp [padicValNat_eq_zero_of_not_dvd hda]
    have hsub : ((a : ℕ) : PadicAlgCl (p : ℕ)) - -((b : ℕ) : PadicAlgCl (p : ℕ)) =
        ((c : ℕ) : PadicAlgCl (p : ℕ)) := by
      rw [sub_neg_eq_add, ← Nat.cast_add, he]
    have hjt : JExact (((a : ℕ) : PadicAlgCl (p : ℕ)) - -((b : ℕ) : PadicAlgCl (p : ℕ)))
        ((padicValNat (p : ℕ) c : ℕ) : ℝ) (((padicValNat (p : ℕ) c : ℕ) : ℝ) - 1) := by
      rw [hsub]
      exact JExact.natCast hc_pos.ne'
    have hord : ((padicValNat (p : ℕ) c : ℕ) : ℝ) = 0 ∨
        (M : ℝ) ≤ ((padicValNat (p : ℕ) c : ℕ) : ℝ) := by
      rcases padicValNat_eq_zero_or_ge p.prop fc with h0 | hM
      · left; exact_mod_cast h0
      · right; exact_mod_cast hM
    refine Fiber.Input.mk hpa hpb hmin hjt hord le_rfl ?_
    rw [sub_zero, nat_factorization_eq_padicValNat c p.prop]
  have hbd := Fiber.bound cyclic_global_unconditional hval hfam hps hA_lo harch hloc
  simp only [Fintype.card_punit] at hbd
  linarith [hA_hi, Fiber.expense_four]

private lemma inv2_fourth_ge :
    (84089 : ℝ) / 100000 ≤ Real.exp (-(Shape.square.weightLog false) / 2) := by
  have heq : -(Shape.square.weightLog false) / 2 = -(Real.log 2 / (4 : ℕ)) := by
    simp [Shape.weightLog]
    ring
  rw [heq]
  exact exp_neg_log_div_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma fiber_four_unitGain_ge {M r : ℝ} (_hM : M ≠ 0) (hr : 0 ≤ r)
    (hsq : r ^ 2 ≤ (21 / 8 : ℝ) * (((M - 1) / M) * (2 * 1 - (M - 1) / M))) :
    16 / 13 * (r - 1) ≤ Fiber.four.unitGain M true ∧
      16 / 13 * ((84089 / 100000 : ℝ) * r - 1) ≤ Fiber.four.unitGain M false := by
  have hprod : r ≤ Real.sqrt (21 / 8) * Real.sqrt (((M - 1) / M) * (2 * 1 - (M - 1) / M)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact sqrt_ge_of_sq_le hr hsq
  have hden : (21 / 8 : ℝ) - 1 = 13 / 8 := by norm_num
  constructor
  · simp only [Fiber.unitGain, Shape.score, Fiber.q, Fiber.s, ↓reduceIte, Shape.weightLog,
      neg_zero, zero_div, Real.exp_zero, one_mul, hden]
    linarith
  · simp only [Fiber.unitGain, Shape.score, Fiber.q, Fiber.s, ↓reduceIte, hden]
    have hmul : (84089 / 100000 : ℝ) * r ≤
        Real.exp (-Shape.square.weightLog false / 2) *
          (Real.sqrt (21 / 8) * Real.sqrt (((M - 1) / M) * (2 * 1 - (M - 1) / M))) :=
      mul_le_mul inv2_fourth_ge hprod hr (Real.exp_pos _).le
    rw [← mul_assoc] at hmul
    linarith

private lemma valid_four_M5 : Fiber.four.Valid 5 (5675 / 10000) := by
  refine ⟨by simp [Fiber.minM]; norm_num, by simp [Fiber.cap]; norm_num, ?_⟩
  have ⟨ht, hf⟩ := fiber_four_unitGain_ge (M := 5) (r := 15874 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
  have hsame : Fiber.four.same = false := rfl
  rw [hsame]
  linarith

private lemma valid_four_M6 : Fiber.four.Valid 6 (5789 / 10000) := by
  refine ⟨by simp [Fiber.minM]; norm_num, by simp [Fiber.cap]; norm_num, ?_⟩
  have ⟨ht, hf⟩ := fiber_four_unitGain_ge (M := 6) (r := 15975 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
  have hsame : Fiber.four.same = false := rfl
  rw [hsame]
  linarith

private lemma valid_four_M7 : Fiber.four.Valid 7 (5857 / 10000) := by
  refine ⟨by simp [Fiber.minM]; norm_num, by simp [Fiber.cap]; norm_num, ?_⟩
  have ⟨ht, hf⟩ := fiber_four_unitGain_ge (M := 7) (r := 16035 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
  have hsame : Fiber.four.same = false := rfl
  rw [hsame]
  linarith

/-- Unconditional upper bound `c < 2 ^ 51` for coprime `Full 4 a, Full 4 b, Full 5 c`, `a + b = c`. -/
theorem four_four_five_c_lt_pow51 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full 5 c) :
    c < 2 ^ 51 := by
  by_cases h42 : c < 2 ^ 42
  · exact lt_trans h42 (by norm_num)
  · push Not at h42
    have hbd := fiber_four_M_log_bound (M := 5) (j := 5675 / 10000)
      (by simpa using valid_four_M5) ha hb he hab h42 fa fb fc
    apply log_two_pow_lt_imp_lt (by omega)
    push_cast
    linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

/-- Every coprime `5`-full sum `a + b = c` (`0 < a, b`) lies strictly inside `2 ^ 42 ≤ c < 2 ^ 51`. -/
theorem five_full_c_in_window51 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 5 a)
    (fb : JSP000780.Targets.Full 5 b)
    (fc : JSP000780.Targets.Full 5 c) :
    2 ^ 42 ≤ c ∧ c < 2 ^ 51 := by
  have fa4 := full_mono (by decide : 4 ≤ 5) fa
  have fb4 := full_mono (by decide : 4 ≤ 5) fb
  have fc4 := full_mono (by decide : 4 ≤ 5) fc
  refine ⟨?_, four_four_five_c_lt_pow51 ha hb he hab fa4 fb4 fc⟩
  by_contra hlt
  push Not at hlt
  exact no_four_full_sum_below_42 fa4 fb4 fc4 hab hlt he

/-- Unconditional upper bound `c < 2 ^ 44` for coprime `Full 4 a, Full 4 b, Full 6 c`, `a + b = c`. -/
theorem four_four_six_c_lt_pow44 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full 6 c) :
    c < 2 ^ 44 := by
  by_cases h42 : c < 2 ^ 42
  · exact lt_trans h42 (by norm_num)
  · push Not at h42
    have hbd := fiber_four_M_log_bound (M := 6) (j := 5789 / 10000)
      (by simpa using valid_four_M6) ha hb he hab h42 fa fb fc
    apply log_two_pow_lt_imp_lt (by omega)
    push_cast
    linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

/-- Unconditional upper bound `c < 2 ^ 40` for coprime `Full 4 a, Full 4 b, Full 7 c`, `a + b = c`. -/
theorem four_four_seven_c_lt_pow40 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full 7 c) :
    c < 2 ^ 40 := by
  by_cases h42 : c < 2 ^ 42
  · exfalso
    exact no_four_full_sum_below_42 fa fb (full_mono (by decide : 4 ≤ 7) fc) hab h42 he
  · push Not at h42
    have hbd := fiber_four_M_log_bound (M := 7) (j := 5857 / 10000)
      (by simpa using valid_four_M7) ha hb he hab h42 fa fb fc
    apply log_two_pow_lt_imp_lt (by omega)
    push_cast
    linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

/-- Unconditional impossibility of `a + b = c` for coprime `Full 4 a, Full 4 b, Full 7 c`. -/
theorem no_four_four_seven_sum {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full 7 c) :
    a + b ≠ c := by
  intro he
  have h40 := four_four_seven_c_lt_pow40 ha hb he hab fa fb fc
  exact no_four_full_sum_below_42 fa fb (full_mono (by decide : 4 ≤ 7) fc) hab
    (lt_trans h40 (by norm_num)) he

/-- Unconditional impossibility of `a + b = c` for any `M ≥ 7` and coprime `Full 4 a, Full 4 b, Full M c`. -/
theorem no_four_four_ge_seven_sum {M a b c : ℕ} (hM : 7 ≤ M)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full M c) :
    a + b ≠ c :=
  no_four_four_seven_sum ha hb hab fa fb (full_mono hM fc)

/-! ## Part 2: `Shape.hex` at `q = 3` closes all coprime `6`-full sums (`r = 6`) unconditionally -/

private lemma hex_score_hom {σ k d : ℝ} (hk : 0 ≤ k) :
    Shape.score 3 σ k (k * d) = k * Shape.score 3 σ 1 d := by
  simp only [Shape.score]
  have hq : (3 : ℝ) - 1 = 2 := by norm_num
  have hrad : k * d * (2 * k - k * d) = k ^ 2 * (d * (2 * 1 - d)) := by ring
  rw [hq, hrad, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
  ring

private lemma hex_exp_true_ge :
    (9646 : ℝ) / 10000 ≤ Real.exp (-Shape.hex.weightLog true / 2) := by
  have heq : -Shape.hex.weightLog true / 2 = -(Real.log (4 / 3) / (8 : ℕ)) := by
    simp [Shape.weightLog]
    ring
  rw [heq]
  exact exp_neg_log_div_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hex_exp_false_ge :
    (7329 : ℝ) / 10000 ≤ Real.exp (-Shape.hex.weightLog false / 2) := by
  have heq : -Shape.hex.weightLog false / 2 = -(Real.log 12 / (8 : ℕ)) := by
    simp [Shape.weightLog]
    ring
  rw [heq]
  exact exp_neg_log_div_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma hex_score_3_ge {d r : ℝ} (hr : 0 ≤ r) (hsq : r ^ 2 ≤ 3 * (d * (2 * 1 - d))) :
    (9646 / 10000 : ℝ) * r - 1 ≤ Shape.score 3 (Shape.hex.weightLog true) 1 d ∧
      (7329 / 10000 : ℝ) * r - 1 ≤ Shape.score 3 (Shape.hex.weightLog false) 1 d := by
  have hprod : r ≤ Real.sqrt 3 * Real.sqrt (d * (2 * 1 - d)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact sqrt_ge_of_sq_le hr hsq
  have hq : (3 : ℝ) - 1 = 2 := by norm_num
  constructor
  · simp only [Shape.score, hq]
    have hmul := mul_le_mul hex_exp_true_ge hprod hr (Real.exp_pos _).le
    rw [← mul_assoc] at hmul
    linarith
  · simp only [Shape.score, hq]
    have hmul := mul_le_mul hex_exp_false_ge hprod hr (Real.exp_pos _).le
    rw [← mul_assoc] at hmul
    linarith

private lemma hex_score_56 :
    (647 / 1000 : ℝ) ≤ Shape.score 3 (Shape.hex.weightLog true) 1 (5 / 6) ∧
      (251 / 1000 : ℝ) ≤ Shape.score 3 (Shape.hex.weightLog false) 1 (5 / 6) := by
  have ⟨h1, h2⟩ := hex_score_3_ge (d := 5 / 6) (r := 17078 / 10000) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma hex_score_34 :
    (617 / 1000 : ℝ) ≤ Shape.score 3 (Shape.hex.weightLog true) 1 (3 / 4) ∧
      (229 / 1000 : ℝ) ≤ Shape.score 3 (Shape.hex.weightLog false) 1 (3 / 4) := by
  have ⟨h1, h2⟩ := hex_score_3_ge (d := 3 / 4) (r := 1677 / 1000) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private def hexLoss (p : Nat.Primes) : ℝ :=
  (if (p : ℕ) = 2 then (1 : ℝ) else 0) + (if (p : ℕ) = 3 then (1 / 2 : ℝ) else 0)

private lemma hex_local_inactive_pair {p : Nat.Primes} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 6 a) (fb : JSP000780.Targets.Full 6 b)
    {z : PadicAlgCl (p : ℕ)}
    (hz : z ^ 2 = ((a : ℕ) : PadicAlgCl (p : ℕ)) / -((b : ℕ) : PadicAlgCl (p : ℕ))) :
    Shape.hex.Local p 3 z (-hexLoss p) := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
  set w2 : ℝ := (padicValNat (p : ℕ) 2 : ℝ)
  have hw2 : VExact (p : ℕ) ((2 : ℕ) : PadicAlgCl (p : ℕ)) w2 :=
    (JExact.natCast (n := 2) (by norm_num)).val
  have hw2_val : w2 = if (p : ℕ) = 2 then 1 else 0 := by
    by_cases hp2 : (p : ℕ) = 2
    · simp [w2, hp2, Nat.padicValNat_def, Nat.multiplicity_self]
    · have hnd : ¬ (p : ℕ) ∣ 2 := fun hd =>
        hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left p.prop.ne_one)
      simp [w2, hp2, padicValNat_eq_zero_of_not_dvd hnd]
  have hta : ∃ m D : ℝ,
      JExact (z ^ 2) m (m - D) ∧ 0 ≤ D ∧ -D + |m| / 6 ≥ 0 := by
    rcases padicValNat_eq_zero_or_ge p.prop fa with ha0 | ha6
    · rcases padicValNat_eq_zero_or_ge p.prop fb with hb0 | hb6
      · refine ⟨0, 0, ?_, le_rfl, by norm_num⟩
        rw [hz]
        have hja := jExact_natCast_zero ha.ne' ha0
        have hjb := (jExact_natCast_zero hb.ne' hb0).neg
        simpa using (show JExact _ (0 : ℝ) (0 - 0) by simpa using hja).div_loss (show JExact _ (0 : ℝ) (0 - 0) by simpa using hjb)
      · set v : ℝ := (padicValNat (p : ℕ) b : ℝ)
        have hv6 : (6 : ℝ) ≤ v := by dsimp [v]; exact_mod_cast hb6
        refine ⟨-v, 1, ?_, by norm_num, ?_⟩
        · rw [hz]
          have hja := (jExact_natCast_zero ha.ne' ha0).mono (by norm_num : (0 : ℝ) - 1 ≤ 0)
          have hjb := (JExact.natCast (p := (p : ℕ)) hb.ne').neg
          simpa [v] using hja.div_loss hjb
        · rw [abs_neg, abs_of_nonneg (by linarith)]
          linarith
    · have hdb : ¬ (p : ℕ) ∣ b := fun hdb => by
        have hda : (p : ℕ) ∣ a := Nat.dvd_of_mod_eq_zero <| by
          by_contra h
          have : padicValNat (p : ℕ) a = 0 :=
            padicValNat_eq_zero_of_not_dvd (fun hd => h (Nat.mod_eq_zero_of_dvd hd))
          omega
        exact p.prop.ne_one (Nat.eq_one_of_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hda hdb))
      have hb0 : padicValNat (p : ℕ) b = 0 := padicValNat_eq_zero_of_not_dvd hdb
      set u : ℝ := (padicValNat (p : ℕ) a : ℝ)
      have hu6 : (6 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast ha6
      refine ⟨u, 1, ?_, by norm_num, ?_⟩
      · rw [hz]
        have hja := JExact.natCast (p := (p : ℕ)) ha.ne'
        have hjb := (jExact_natCast_zero hb.ne' hb0).neg.mono (by norm_num : (0 : ℝ) - 1 ≤ 0)
        simpa [u] using hja.div_loss hjb
      · rw [abs_of_nonneg (by linarith)]
        linarith
  rcases hta with ⟨m, D, hjm, hD, hbal⟩
  have hjz : JExact z (m / (2 : ℕ)) (m / (2 : ℕ) - D - w2) := hjm.of_pow hw2
  have hjz' : JExact z (m / 2) (m / 2 - (D + w2)) := by
    simpa only [Nat.cast_ofNat, sub_sub] using hjz
  refine Shape.Local.inactive hjz' (by rw [hw2_val]; split_ifs <;> linarith) ?_
  have habs : |m / 2| / (Shape.hex.n : ℝ) = |m| / 6 := by
    simp [Shape.n, abs_div]
    ring
  rw [habs, hw2_val]
  simp only [Shape.vd, Shape.wild, Shape.n, hexLoss, le_min_iff]
  by_cases hp2 : (p : ℕ) = 2 <;> by_cases hp3 : (p : ℕ) = 3 <;> (try omega) <;> simp [hp2, hp3] <;> linarith

private lemma hex_active_pair_from_minus {p : Nat.Primes} {t : ℕ} (ht6 : 6 ≤ t)
    {r : PadicAlgCl (p : ℕ)} {w2 : ℝ}
    (hw2_val : w2 = if (p : ℕ) = 2 then 1 else 0)
    (hrm : JExact (r - 1) ((t : ℝ) - w2) ((t : ℝ) - w2 - 1)) :
    ∃ dt df : ℝ,
      Shape.hex.Local p 3 r dt ∧ Shape.hex.Local p 3 (-r) df ∧
        2 * ((449 / 1000 : ℝ) * (t : ℝ) - hexLoss p) ≤ dt + df := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
  let tr : ℝ := (t : ℝ)
  have ht6' : (6 : ℝ) ≤ tr := by dsimp [tr]; exact_mod_cast ht6
  have hjb_t : JBound (r - Shape.ε true) (tr - w2) (tr - w2 - 1) := by
    simpa [Shape.ε] using JBound.mk hrm.val.le hrm.der
  have hneg_eq : (-r) - Shape.ε false = -(r - 1) := by simp [Shape.ε]; ring
  have hjb_f : JBound ((-r) - Shape.ε false) (tr - w2) (tr - w2 - 1) := by
    rw [hneg_eq]
    have hn := hrm.neg
    exact JBound.mk hn.val.le hn.der
  have ⟨s56t, s56f⟩ := hex_score_56
  have ⟨s34t, s34f⟩ := hex_score_34
  by_cases hp2 : (p : ℕ) = 2
  · have hp3 : (p : ℕ) ≠ 3 := by omega
    simp only [hw2_val, hp2, ↓reduceIte] at hjb_t hjb_f
    by_cases ht7 : 7 ≤ t
    · have ht7' : (7 : ℝ) ≤ tr := by dsimp [tr]; exact_mod_cast ht7
      refine ⟨Shape.score 3 (Shape.hex.weightLog true) (tr - 1) ((tr - 1) * (5 / 6)),
        Shape.score 3 (Shape.hex.weightLog false) (tr - 1) ((tr - 1) * (5 / 6)), ?_, ?_, ?_⟩
      · refine Shape.Local.active true (tr - 1) ((tr - 1) * (5 / 6)) hjb_t ?_ ?_ ?_ ?_ ?_ ?_
        all_goals (try simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.n, hp3]); try linarith
      · refine Shape.Local.active false (tr - 1) ((tr - 1) * (5 / 6)) hjb_f ?_ ?_ ?_ ?_ ?_ ?_
        all_goals (try simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.n, hp3]); try linarith
      · rw [hex_score_hom (by linarith), hex_score_hom (by linarith)]
        simp [hexLoss, hp2]
        nlinarith
    · have ht7' : tr ≤ 7 := by dsimp [tr]; exact_mod_cast (show t ≤ 7 by omega)
      refine ⟨Shape.score 3 (Shape.hex.weightLog true) (tr - 1) ((tr - 1) * (3 / 4)),
        Shape.score 3 (Shape.hex.weightLog false) (tr - 1) ((tr - 1) * (3 / 4)), ?_, ?_, ?_⟩
      · refine Shape.Local.active true (tr - 1) ((tr - 1) * (3 / 4)) hjb_t ?_ ?_ ?_ ?_ ?_ ?_
        all_goals (try simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.n, hp3]); try linarith
      · refine Shape.Local.active false (tr - 1) ((tr - 1) * (3 / 4)) hjb_f ?_ ?_ ?_ ?_ ?_ ?_
        all_goals (try simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.n, hp3]); try linarith
      · rw [hex_score_hom (by linarith), hex_score_hom (by linarith)]
        simp [hexLoss, hp2]
        nlinarith
  · simp only [hw2_val, hp2, ↓reduceIte, sub_zero] at hjb_t hjb_f
    by_cases hp3 : (p : ℕ) = 3
    · by_cases ht8 : 8 ≤ t
      · have ht8' : (8 : ℝ) ≤ tr := by dsimp [tr]; exact_mod_cast ht8
        refine ⟨1 + Shape.score 3 (Shape.hex.weightLog true) (tr - 3 / 2) ((tr - 3 / 2) * (5 / 6)),
          Shape.score 3 (Shape.hex.weightLog false) (tr - 1 / 2) ((tr - 1 / 2) * (5 / 6)),
          ?_, ?_, ?_⟩
        · refine Shape.Local.active true (tr - 3 / 2) ((tr - 3 / 2) * (5 / 6))
            hjb_t ?_ ?_ ?_ ?_ ?_ ?_
          all_goals (try simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.n, hp3]); try linarith
        · refine Shape.Local.active false (tr - 1 / 2) ((tr - 1 / 2) * (5 / 6))
            hjb_f ?_ ?_ ?_ ?_ ?_ ?_
          all_goals (try simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.n, hp3]); try linarith
        · rw [hex_score_hom (by linarith), hex_score_hom (by linarith)]
          simp [hexLoss, hp3]
          nlinarith
      · have ht8' : tr ≤ 8 := by dsimp [tr]; exact_mod_cast (show t ≤ 8 by omega)
        refine ⟨1 + Shape.score 3 (Shape.hex.weightLog true) (tr - 3 / 2) ((tr - 3 / 2) * (3 / 4)),
          Shape.score 3 (Shape.hex.weightLog false) (tr - 1 / 2) ((tr - 1 / 2) * (3 / 4)),
          ?_, ?_, ?_⟩
        · refine Shape.Local.active true (tr - 3 / 2) ((tr - 3 / 2) * (3 / 4))
            hjb_t ?_ ?_ ?_ ?_ ?_ ?_
          all_goals (try simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.n, hp3]); try linarith
        · refine Shape.Local.active false (tr - 1 / 2) ((tr - 1 / 2) * (3 / 4))
            hjb_f ?_ ?_ ?_ ?_ ?_ ?_
          all_goals (try simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.n, hp3]); try linarith
        · rw [hex_score_hom (by linarith), hex_score_hom (by linarith)]
          simp [hexLoss, hp3]
          nlinarith
    · refine ⟨Shape.score 3 (Shape.hex.weightLog true) tr (tr * (5 / 6)),
        Shape.score 3 (Shape.hex.weightLog false) tr (tr * (5 / 6)), ?_, ?_, ?_⟩
      · refine Shape.Local.active true tr (tr * (5 / 6)) hjb_t ?_ ?_ ?_ ?_ ?_ ?_
        all_goals (try simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.n, hp3]); try linarith
      · refine Shape.Local.active false tr (tr * (5 / 6)) hjb_f ?_ ?_ ?_ ?_ ?_ ?_
        all_goals (try simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.n, hp3]); try linarith
      · rw [hex_score_hom (by linarith), hex_score_hom (by linarith)]
        simp [hexLoss, hp2, hp3]
        nlinarith

private lemma exists_sqrt_qbar (z : Qbar) : ∃ r : Qbar, r ^ 2 = z := by
  let f : Polynomial Qbar := Polynomial.X ^ 2 - Polynomial.C z
  have hdeg : f.degree ≠ 0 := by
    have : f.natDegree = 2 := by
      simp [f]
    rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at this), this]
    norm_num
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hdeg
  refine ⟨r, ?_⟩
  simp [f] at hr
  exact sub_eq_zero.mp hr

/-- **Unconditional exclusion of all coprime `6`-full sums (`a + b ≠ c`):**
Obtained by instantiating `Global Shape.Local` at `Shape.hex` with spectral parameter `q = 3`
(giving `c < 2 ^ 42`) and combining with `Mask42` (`no_four_full_sum_below_42`). -/
theorem no_six_full_sum {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 6 a)
    (fb : JSP000780.Targets.Full 6 b)
    (fc : JSP000780.Targets.Full 6 c) :
    a + b ≠ c := by
  intro he
  have hc_pos : 0 < c := by omega
  by_cases h42 : c < 2 ^ 42
  · exact no_four_full_sum_below_42
      (full_mono (by decide : 4 ≤ 6) fa)
      (full_mono (by decide : 4 ≤ 6) fb)
      (full_mono (by decide : 4 ≤ 6) fc) hab h42 he
  push Not at h42
  obtain ⟨_, hbc, _⟩ := coprime_sum_pairwise hab he
  obtain ⟨w, hw⟩ := Shape.exists_root (K := Qbar) Shape.hex
  obtain ⟨α, hα⟩ := exists_sqrt_qbar (a : Qbar)
  obtain ⟨β, hβ⟩ := exists_sqrt_qbar (-(b : Qbar))
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0] at hα; simp at hα
    exact ha.ne' (Nat.cast_eq_zero.mp hα.symm)
  have hβ_ne : β ≠ 0 := by
    intro h0; rw [h0] at hβ; simp at hβ
    exact hb.ne' hβ
  let r0 : Qbar := α / β
  have hr0_sq : r0 ^ 2 = (a : Qbar) / -(b : Qbar) := by
    simp [r0, div_pow, hα, hβ]
  have hr0_ne0 : r0 ≠ 0 := div_ne_zero hα_ne hβ_ne
  have hr0_sq_ne1 : r0 ^ 2 ≠ 1 := by
    rw [hr0_sq]
    intro h1
    have hnb : -(b : Qbar) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hb.ne')
    have hab0 : ((a + b : ℕ) : Qbar) = 0 := by
      push_cast
      have := (div_eq_one_iff_eq hnb).mp h1
      linear_combination this
    exact hc_pos.ne' (by simpa [he] using hab0)
  let R : Finset Qbar := {r0, -r0, r0⁻¹, -r0⁻¹}
  have hR_card : R.card ≤ 4 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    simp
  have hR_pos : 0 < R.card := Finset.card_pos.mpr ⟨r0, by simp [R]⟩
  have hR_ok : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    intro t ht
    have htsq : t ^ 2 = r0 ^ 2 ∨ t ^ 2 = (r0 ^ 2)⁻¹ := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp [inv_pow]
    refine ⟨?_, ?_, ?_⟩
    · intro h0; rw [h0, zero_pow (by norm_num)] at htsq
      rcases htsq with h | h
      · exact hr0_ne0 (sq_eq_zero_iff.mp h.symm)
      · exact hr0_ne0 (sq_eq_zero_iff.mp (inv_eq_zero.mp h.symm))
    · intro h1; rw [h1, one_pow] at htsq
      rcases htsq with h | h
      · exact hr0_sq_ne1 h.symm
      · exact hr0_sq_ne1 (inv_eq_one.mp h.symm)
    · intro h1; rw [h1, neg_one_sq] at htsq
      rcases htsq with h | h
      · exact hr0_sq_ne1 h.symm
      · exact hr0_sq_ne1 (inv_eq_one.mp h.symm)
  have hR_stab : inverseStable w R := by
    intro t ht σ
    have hσ_sq : (σ r0) ^ 2 = r0 ^ 2 := by
      rw [← map_pow, hr0_sq, map_div₀, map_neg, map_natCast, map_natCast]
    have hσ_cases : σ r0 = r0 ∨ σ r0 = -r0 := sq_eq_sq_iff_eq_or_eq_neg.mp hσ_sq
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    constructor <;> intro _
    · rcases ht with rfl | rfl | rfl | rfl <;>
        rcases hσ_cases with hs | hs <;> simp [map_neg, map_inv₀, hs]
    · rcases ht with rfl | rfl | rfl | rfl <;>
        rcases hσ_cases with hs | hs <;> simp [map_neg, map_inv₀, hs]
  let X : Bool → Qbar := fun _ => α
  let Y : Bool → Qbar := fun i => if i then β else -β
  have hXY_mem : ∀ i : Bool, X i / Y i ∈ R := by
    intro i; cases i <;> simp [X, Y, R, r0, div_neg]
  let xa : ℝ := (a : ℝ) ^ ((1 : ℝ) / 3)
  let yb : ℝ := (b : ℝ) ^ ((1 : ℝ) / 3)
  have hxa_nn : 0 ≤ xa := Real.rpow_nonneg (Nat.cast_nonneg a) _
  have hyb_nn : 0 ≤ yb := Real.rpow_nonneg (Nat.cast_nonneg b) _
  have hxa3 : xa ^ (3 : ℕ) = (a : ℝ) := by
    simp only [xa, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg a)]
    norm_num
  have hyb3 : yb ^ (3 : ℕ) = (b : ℝ) := by
    simp only [yb, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]
    norm_num
  have hxy_pos : 0 < xa + yb := by
    have : 0 < xa := Real.rpow_pos_of_pos (by exact_mod_cast ha) _
    linarith
  let A : ℝ := Real.log (xa + yb)
  have hab_real : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast he
  have hc_real_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hA_lo : 9 ≤ A := by
    have hcube : (c : ℝ) ≤ (xa + yb) ^ (3 : ℕ) := by
      nlinarith [mul_nonneg (sq_nonneg xa) hyb_nn, mul_nonneg hxa_nn (sq_nonneg yb)]
    have hc42' : ((2 : ℝ) ^ (42 : ℕ)) ≤ (c : ℝ) := by exact_mod_cast h42
    have hlog := Real.log_le_log (by positivity) (le_trans hc42' hcube)
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith [Real.log_two_gt_d9]
  have hA_hi : A ≤ Real.log (c : ℝ) / 3 + 2 * Real.log 2 / 3 := by
    have hcube : (xa + yb) ^ (3 : ℕ) ≤ 4 * (c : ℝ) := by
      nlinarith [sq_nonneg (xa - yb)]
    have hlog := Real.log_le_log (pow_pos hxy_pos 3) hcube
    rw [Real.log_pow, Real.log_mul (by norm_num) hc_real_pos.ne',
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have harch : ∀ (i : Bool) (σ : Qbar →+* ℂ),
      Real.log (‖σ (X i)‖ ^ (2 / (Shape.hex.n : ℝ)) + ‖σ (Y i)‖ ^ (2 / (Shape.hex.n : ℝ))) ≤ A := by
    intro i σ
    have hnα : ‖σ α‖ = (a : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : ‖σ α‖ ^ (2 : ℕ) = (a : ℝ) := by
        rw [← norm_pow, ← map_pow, hα, map_natCast, Complex.norm_natCast]
      rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hnβ : ‖σ β‖ = (b : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : ‖σ β‖ ^ (2 : ℕ) = (b : ℝ) := by
        rw [← norm_pow, ← map_pow, hβ, map_neg, map_natCast, norm_neg, Complex.norm_natCast]
      rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hpa : ‖σ α‖ ^ (2 / (3 : ℝ)) = xa := by
      rw [hnα, ← Real.rpow_mul (Nat.cast_nonneg a)]; norm_num [xa]
    have hpb : ‖σ β‖ ^ (2 / (3 : ℝ)) = yb := by
      rw [hnβ, ← Real.rpow_mul (Nat.cast_nonneg b)]; norm_num [yb]
    cases i <;> simp [X, Y, Shape.n, map_neg, norm_neg, hpa, hpb, A]
  let g : Nat.Primes → ℝ :=
    fun p => (449 / 1000 : ℝ) * (c.factorization (p : ℕ) : ℝ) - hexLoss p
  have hps_loss : HasPrimeSum hexLoss (Real.log 2 + (1 / 2 : ℝ) * Real.log 3) := by
    have h2 : HasPrimeSum (fun p : Nat.Primes => if (p : ℕ) = 2 then (1 : ℝ) else 0) (Real.log 2) :=
      HasPrimeSum.two
    have h3 : HasPrimeSum (fun p : Nat.Primes => if (p : ℕ) = 3 then (1 / 2 : ℝ) else 0)
        ((1 / 2 : ℝ) * Real.log 3) :=
      (HasPrimeSum.three.const_mul (1 / 2)).congr (fun p => by split_ifs <;> ring)
    exact h2.add h3
  have hps_g : HasPrimeSum g
      ((449 / 1000 : ℝ) * Real.log (c : ℝ) - (Real.log 2 + (1 / 2 : ℝ) * Real.log 3)) :=
    ((HasPrimeSum.factorization c).const_mul (449 / 1000)).sub hps_loss
  let cap : Nat.Primes → ℝ := fun _ => 0
  have hps_cap : HasPrimeSum cap 0 := HasPrimeSum.zero
  have hloc : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl (p : ℕ)),
      ∃ d : Bool → ℝ,
        (∀ i : Bool, Shape.hex.Local p 3 (σ (X i) / σ (Y i)) (d i) ∧
            Shape.hex.padMin (σ (X i)) (σ (Y i)) ≤ cap p) ∧
          (Fintype.card Bool : ℝ) * g p ≤ ∑ i : Bool, (d i + Shape.hex.padMin (σ (X i)) (σ (Y i))) := by
    intro p σ
    have : Fact (Nat.Prime (p : ℕ)) := ⟨p.prop⟩
    have hvα : padVal (σ α) = (padicValNat (p : ℕ) a : ℝ) / (2 : ℕ) := by
      have hsq : (σ α) ^ (2 : ℕ) = ((a : ℕ) : PadicAlgCl (p : ℕ)) := by
        rw [← map_pow, hα, map_natCast]
      have hve := (JExact.natCast (p := (p : ℕ)) ha.ne').val
      rw [← hsq] at hve
      exact (VExact.of_pow hve (by norm_num)).padVal
    have hvβ : ∀ i : Bool, padVal (σ (Y i)) = (padicValNat (p : ℕ) b : ℝ) / (2 : ℕ) := by
      intro i
      have hsq : (σ (Y i)) ^ (2 : ℕ) = -((b : ℕ) : PadicAlgCl (p : ℕ)) := by
        cases i <;> simp [Y, ← map_pow, hβ, map_neg, map_natCast]
      have hve := (JExact.natCast (p := (p : ℕ)) hb.ne').neg.val
      rw [← hsq] at hve
      exact (VExact.of_pow hve (by norm_num)).padVal
    have hpm : ∀ i : Bool, Shape.hex.padMin (σ (X i)) (σ (Y i)) = 0 := by
      intro i
      simp only [Shape.padMin, Shape.n, X, hvα, hvβ i]
      by_cases hda : (p : ℕ) ∣ a
      · have hdb : ¬ (p : ℕ) ∣ b := fun hdb =>
          p.prop.ne_one (Nat.eq_one_of_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hda hdb))
        simp [padicValNat_eq_zero_of_not_dvd hdb]
        exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
      · simp [padicValNat_eq_zero_of_not_dvd hda]
        exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    set r : PadicAlgCl (p : ℕ) := σ α / σ β
    have hr_sq : r ^ 2 = ((a : ℕ) : PadicAlgCl (p : ℕ)) / -((b : ℕ) : PadicAlgCl (p : ℕ)) := by
      simp [r, div_pow, ← map_pow, hα, hβ, map_neg, map_natCast]
    have hnr_sq : (-r) ^ 2 = ((a : ℕ) : PadicAlgCl (p : ℕ)) / -((b : ℕ) : PadicAlgCl (p : ℕ)) := by
      simpa [neg_sq] using hr_sq
    rcases padicValNat_eq_zero_or_ge p.prop fc with hc0 | hc6
    · refine ⟨fun _ => -hexLoss p, ?_, ?_⟩
      · intro i
        refine ⟨?_, by rw [hpm i]⟩
        cases i
        · simpa [X, Y, r, map_neg, div_neg] using
            hex_local_inactive_pair (p := p) ha hb hab fa fb hnr_sq
        · simpa [X, Y, r] using
            hex_local_inactive_pair (p := p) ha hb hab fa fb hr_sq
      · simp [g, hpm, nat_factorization_eq_padicValNat c p.prop, hc0]
    · have hdb : ¬ (p : ℕ) ∣ b := fun hdb => by
        have hdc : (p : ℕ) ∣ c := Nat.dvd_of_mod_eq_zero <| by
          by_contra h
          have : padicValNat (p : ℕ) c = 0 :=
            padicValNat_eq_zero_of_not_dvd (fun hd => h (Nat.mod_eq_zero_of_dvd hd))
          omega
        exact p.prop.ne_one (Nat.eq_one_of_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd hdb hdc))
      have hb0 : padicValNat (p : ℕ) b = 0 := padicValNat_eq_zero_of_not_dvd hdb
      have hnb : ((b : ℕ) : PadicAlgCl (p : ℕ)) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      have hsq1 : r ^ 2 - 1 = -(((c : ℕ) : PadicAlgCl (p : ℕ)) / ((b : ℕ) : PadicAlgCl (p : ℕ))) := by
        rw [hr_sq, div_neg]
        field_simp
        have he' : ((a : ℕ) : PadicAlgCl (p : ℕ)) + (b : ℕ) = (c : ℕ) := by exact_mod_cast he
        linear_combination -he'
      have hjsq1 : JExact (r ^ 2 - 1) (padicValNat (p : ℕ) c : ℝ)
          ((padicValNat (p : ℕ) c : ℝ) - 1) := by
        rw [hsq1]
        have hjc := JExact.natCast (p := (p : ℕ)) hc_pos.ne'
        have hjb := (jExact_natCast_zero hb.ne' hb0).mono (by norm_num : (0 : ℝ) - 1 ≤ 0)
        simpa using (hjc.div_loss hjb).neg
      set w2 : ℝ := (padicValNat (p : ℕ) 2 : ℝ)
      have hw2 : VExact (p : ℕ) (2 : PadicAlgCl (p : ℕ)) w2 := by
        simpa using (JExact.natCast (p := (p : ℕ)) (n := 2) (by norm_num)).val
      have hw2_val : w2 = if (p : ℕ) = 2 then 1 else 0 := by
        by_cases hp2 : (p : ℕ) = 2
        · simp [w2, hp2, Nat.padicValNat_def, Nat.multiplicity_self]
        · have hnd : ¬ (p : ℕ) ∣ 2 := fun hd =>
            hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left p.prop.ne_one)
          simp [w2, hp2, padicValNat_eq_zero_of_not_dvd hnd]
      have ht6' : (6 : ℝ) ≤ (padicValNat (p : ℕ) c : ℝ) := by exact_mod_cast hc6
      have hw2_lt : w2 < (padicValNat (p : ℕ) c : ℝ) := by rw [hw2_val]; split_ifs <;> linarith
      have hw2_le : w2 ≤ (padicValNat (p : ℕ) c : ℝ) - w2 := by rw [hw2_val]; split_ifs <;> linarith
      rcases hjsq1.peel_sq_one hw2 hw2_lt hw2_le with ⟨hrm, _⟩ | ⟨hrp, _⟩
      · obtain ⟨dt, df, hdt, hdf, hsum⟩ := hex_active_pair_from_minus hc6 hw2_val hrm
        refine ⟨fun i => if i then dt else df, ?_, ?_⟩
        · intro i
          refine ⟨?_, by rw [hpm i]⟩
          cases i
          · simpa [X, Y, r, map_neg, div_neg] using hdf
          · simpa [X, Y, r] using hdt
        · simp only [Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, ↓reduceIte,
            Bool.false_eq_true, hpm, add_zero, g, nat_factorization_eq_padicValNat c p.prop]
          exact hsum
      · have hrm' : JExact ((-r) - 1) ((padicValNat (p : ℕ) c : ℝ) - w2)
            ((padicValNat (p : ℕ) c : ℝ) - w2 - 1) := by
          have : (-r) - 1 = -(r + 1) := by ring
          rw [this]
          exact hrp.neg
        obtain ⟨dt, df, hdt, hdf, hsum⟩ := hex_active_pair_from_minus hc6 hw2_val hrm'
        rw [neg_neg] at hdf
        refine ⟨fun i => if i then df else dt, ?_, ?_⟩
        · intro i
          refine ⟨?_, by rw [hpm i]⟩
          cases i
          · simpa [X, Y, r, map_neg, div_neg] using hdt
          · simpa [X, Y, r] using hdf
        · simp only [Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, ↓reduceIte,
            Bool.false_eq_true, hpm, add_zero, g, nat_factorization_eq_padicValNat c p.prop]
          linarith
  have h9 : 9 + primeSum cap ≤ A := by rw [hps_cap.eq, add_zero]; exact hA_lo
  have hglob := cyclic_global_unconditional Shape.hex w R X Y 3 A g cap
    hw hR_stab hR_ok hXY_mem (by norm_num) hps_g.fin hps_cap.fin harch hloc h9
  rw [hps_g.eq] at hglob
  have hdelta : Shape.hex.delta = Real.log 3 / 2 := by
    simp [Shape.delta, Shape.e]
    rw [show (4 : ℝ) - 1 = 3 by norm_num, Real.log_sqrt (by norm_num)]
  have hlogR : Real.log ((Shape.hex.n : ℝ) * (R.card : ℝ) / 2) ≤ Real.log 2 + Real.log 3 := by
    have hR_pos' : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR_pos
    have hR_le' : (R.card : ℝ) ≤ 4 := by exact_mod_cast hR_card
    calc
      Real.log ((Shape.hex.n : ℝ) * (R.card : ℝ) / 2)
          ≤ Real.log 6 := by
            apply Real.log_le_log (by dsimp [Shape.n]; norm_num; exact ⟨r0, by simp [R]⟩)
            simp [Shape.n]; linarith
      _ = Real.log (2 * 3) := by norm_num
      _ = Real.log 2 + Real.log 3 := Real.log_mul (by norm_num) (by norm_num)
  have hbud : budget 3 = 5 * Real.log 3 - 2 * Real.log 2 - 483 / 100 := by
    simp only [budget]
    have h2 : (3 : ℝ) - 1 = 2 := by norm_num
    rw [h2]
    ring
  have hmax_le : max 0 (Real.log ((Shape.hex.n : ℝ) * (R.card : ℝ) / 2) + budget 3) ≤
      10703 / 10000 := by
    apply max_le (by norm_num)
    linarith [hlogR, hbud, log_three_lt_10989, Real.log_two_gt_d9]
  have hlogc_lo : (42 : ℝ) * Real.log 2 ≤ Real.log (c : ℝ) := by
    have hc42' : ((2 : ℝ) ^ (42 : ℕ)) ≤ (c : ℝ) := by exact_mod_cast h42
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hc42'
  rw [hdelta] at hglob
  linarith [hglob, hA_hi, hmax_le, log_three_lt_10989, Real.log_two_lt_d9, Real.log_two_gt_d9]

/-- **Unconditional exclusion of all coprime `r`-full sums for every `r ≥ 6`:**
Closes `Target_JSP000780_HigherPowerful` unconditionally for all `r ≥ 6`. -/
theorem no_higher_powerful_sum_ge_6 {r a b c : ℕ} (hr : 6 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full r a)
    (fb : JSP000780.Targets.Full r b)
    (fc : JSP000780.Targets.Full r c) :
    a + b ≠ c :=
  no_six_full_sum ha hb hab (full_mono hr fa) (full_mono hr fb) (full_mono hr fc)

/-- **Exact unconditional reduction of `Target_JSP000780_HigherPowerful`:**
With `r ≥ 6` unconditionally closed above, `r = 5` confined to `[2 ^ 42, 2 ^ 51)`,
and `r = 4` confined to `[2 ^ 42, 2 ^ 74)`, the entire higher-powerful target reduces
to two finite integer windows. -/
theorem higher_powerful_of_r4_window74_and_r5_window51
    (hr4 : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b →
      2 ^ 42 ≤ c → c < 2 ^ 74 →
      JSP000780.Targets.Full 4 a → JSP000780.Targets.Full 4 b →
      JSP000780.Targets.Full 4 c → a + b ≠ c)
    (hr5 : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b →
      2 ^ 42 ≤ c → c < 2 ^ 51 →
      JSP000780.Targets.Full 5 a → JSP000780.Targets.Full 5 b →
      JSP000780.Targets.Full 5 c → a + b ≠ c) :
    Target_JSP000780_HigherPowerful := by
  intro r hr a b c ha hb _ hab fa fb fc he
  by_cases hr6 : 6 ≤ r
  · exact no_higher_powerful_sum_ge_6 hr6 ha hb hab fa fb fc he
  · by_cases hr5_eq : r = 5
    · subst hr5_eq
      obtain ⟨hlo, hhi⟩ := five_full_c_in_window51 ha hb he hab fa fb fc
      exact hr5 a b c ha hb hab hlo hhi fa fb fc he
    · have hr4_eq : r = 4 := by omega
      subst hr4_eq
      obtain ⟨hlo, hhi⟩ := four_full_c_in_window74 ha hb he hab fa fb fc
      exact hr4 a b c ha hb hab hlo hhi fa fb fc he

#print axioms four_four_five_c_lt_pow51
#print axioms five_full_c_in_window51
#print axioms four_four_six_c_lt_pow44
#print axioms four_four_seven_c_lt_pow40
#print axioms no_four_four_seven_sum
#print axioms no_four_four_ge_seven_sum
#print axioms no_six_full_sum
#print axioms no_higher_powerful_sum_ge_6
#print axioms higher_powerful_of_r4_window74_and_r5_window51

end JSP000780.HigherFullBounds
