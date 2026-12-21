module
public import Erdos939.PosWeightPairOverlap
public import Erdos939.PosPairSpectralInequality
public import Erdos939.PairFiberFourBounds
public import Erdos939.SharpFiberFourCore
public import Erdos939.SharpFiberFourBounds
public import Erdos939.FinalAssembly
public import Erdos939.FourFullEffectiveBound
public import OAI.NumberTheory.Beal.Numerics
public import OAI.NumberTheory.Beal.Cyclic.BridgeFrame
public import OAI.NumberTheory.Beal.Cyclic.BridgeStability
public import OAI.NumberTheory.Beal.Cyclic.BridgeBounds
public import OAI.NumberTheory.Beal.Cyclic.BridgeCyclicFrame
public import OAI.NumberTheory.Beal.Cyclic.BridgeInterpolate
public import OAI.NumberTheory.Beal.Cyclic.LocalWitness
public import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
public import OAI.NumberTheory.Beal.Cyclic.LocalInactive
public import OAI.NumberTheory.Beal.Cyclic.LocalRoot
public import OAI.NumberTheory.Beal.Cyclic.LocalBridge
public import OAI.NumberTheory.Beal.Cyclic.Gain
public import OAI.NumberTheory.Beal.Cyclic.Global
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.FieldTheory.Galois.GaloisClosure

@[expose] public section

/-!
# Positive-Weight Pair-Overlap `Shape.square` Bounds for JSP-000780 (`r30_parallel_push`)

Combines `spectral_inequality_pairExt` (the `(m = 0, m = 1)` Frobenius pair-overlap upgrade of
`OAI.NumberTheory.Beal.Spectral.inequality`) with the `Shape.square` cyclic bridge at
`qPair = 11 / 4` to extract explicit unconditional `p = 2` pair-overlap bonuses:

1. **Odd `c` (`¬ 2 ∣ c`, inactive at `p = 2`)**: each of the two roots carries a zero-weight flag
   with `w = 0, c = 0, d = -log 2`, giving `pairBonus = (q - 2) * log 2` and raising the `p = 2`
   contribution from `-1` to `-1 + (q - 2) / (q - 1) = -4 / 7` at `q = 11 / 4`.
   Result: **`odd_c_lt_pow65`** (`c < 2 ^ 65`, a 9-bit unconditional drop from `2 ^ 74`).
2. **Even `c` with `v_2(c) = 4` (short light slot at `p = 2`)**: the short root carries
   `w = 0, c = log 2, d = 0`, giving `pairBonus = (q - 2) * (log 2 / 2)` (averaged over two roots:
   `+(q - 2) / (4 * (q - 1)) = +3 / 28` at `q = 11 / 4`). Combined with `r27`'s `even_c_stratified_lt`
   for `v_2(c) ≥ 5`:
   Result: **`even_c_lt_pow60`** (`c < 2 ^ 60`, a 2-bit unconditional drop from `2 ^ 62`,
   14 bits total from `2 ^ 74`).
3. **Root-target reduction**: `all_four_targets_of_window65_even60` and
   `all_four_targets_of_window50_and_narrow`.
-/

noncomputable section
set_option autoImplicit false

namespace JSP000780.PosPairOverlap

open Real Filter Topology NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Bridge
open OAI.NumberTheory.Beal.Spectral Weighted OAI.NumberTheory.Transcendence.Arith
open JSP000780.Targets JSP000780.Assembly JSP000780.UnconditionalBounds JSP000780.SharpFiberFour
open JSP000780.PairOverlap
open scoped Classical BigOperators ComplexConjugate Matrix

/-! ### Explicit `pairBonus` evaluations on `freq q hq` at `p = 2` -/

private def twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

private lemma pairBonus_two_inactive {q : ℝ} (hq1 : 1 < q) (hq2 : 2 < q) (hq4 : q ≤ 4)
    {p : Nat.Primes} (hp2 : p.val = 2) {F : Flag}
    (hw : F.w = 0) (hd : F.d = -Real.log 2) :
    pairBonus (freq q hq1) p F = (q - 2) * Real.log 2 := by
  have hp_eq : p = twoPrime := Subtype.ext hp2
  subst hp_eq
  have hq0 : 0 < q := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hband : (twoPrime.val : ℝ) * (freq q hq1).lo < (freq q hq1).hi ∧
      (freq q hq1).hi ≤ (twoPrime.val : ℝ) ^ 2 * (freq q hq1).lo := by
    simp only [twoPrime, freq, Nat.cast_ofNat]
    constructor
    · rw [mul_inv_lt_iff₀ hq0]; linarith
    · rw [le_mul_inv_iff₀ hq0]; linarith
  have hτ : Jets.threshold twoPrime 1 = Real.log 2 / 2 := by
    simp [Jets.threshold, twoPrime]
  have hwidth : 1 / (freq q hq1).lo - (twoPrime.val : ℝ) / (freq q hq1).hi = q - 2 := by
    simp [freq, twoPrime]
  rw [pairBonus, ite_eq_left_of_eq_true _ _ (eq_true hband), hwidth, pairBonusCoeff]
  dsimp only
  rw [hτ]
  simp only [hw, hd, twoPrime, Nat.cast_ofNat, le_refl, neg_neg, Left.neg_neg_iff, hl2, and_self,
    ↓reduceIte]
  have hmax : max 0 (Real.log 2 - Real.log 2 / 2) = Real.log 2 / 2 := by
    rw [show Real.log 2 - Real.log 2 / 2 = Real.log 2 / 2 by ring, max_eq_right (by linarith)]
  rw [hmax]
  ring

private lemma pairBonus_two_light {q : ℝ} (hq1 : 1 < q) (hq2 : 2 < q) (hq4 : q ≤ 4)
    {p : Nat.Primes} (hp2 : p.val = 2) {F : Flag}
    (hw : F.w = 0) (hc : F.c = Real.log 2) (hd : F.d = 0) :
    pairBonus (freq q hq1) p F = (q - 2) * (Real.log 2 / 2) := by
  have hp_eq : p = twoPrime := Subtype.ext hp2
  subst hp_eq
  have hq0 : 0 < q := by linarith
  have hband : (twoPrime.val : ℝ) * (freq q hq1).lo < (freq q hq1).hi ∧
      (freq q hq1).hi ≤ (twoPrime.val : ℝ) ^ 2 * (freq q hq1).lo := by
    simp only [twoPrime, freq, Nat.cast_ofNat]
    constructor
    · rw [mul_inv_lt_iff₀ hq0]; linarith
    · rw [le_mul_inv_iff₀ hq0]; linarith
  have hτ : Jets.threshold twoPrime 1 = Real.log 2 / 2 := by
    simp [Jets.threshold, twoPrime]
  have hwidth : 1 / (freq q hq1).lo - (twoPrime.val : ℝ) / (freq q hq1).hi = q - 2 := by
    simp [freq, twoPrime]
  rw [pairBonus, ite_eq_left_of_eq_true _ _ (eq_true hband), hwidth, pairBonusCoeff]
  dsimp only
  rw [hτ]
  simp only [hw, hc, hd, twoPrime, Nat.cast_ofNat, lt_self_iff_false, and_false, ↓reduceIte]
  rw [min_self]
  ring

private lemma pairBonusExt_two_inactive {q : ℝ} (hq1 : 1 < q) (hq2 : 2 < q) (hq4 : q ≤ 4)
    {p : Nat.Primes} (hp2 : p.val = 2) {F : Flag}
    (hw : F.w = 0) (hd : F.d = -Real.log 2) :
    pairBonusExt (freq q hq1) p F = (q - 2) * Real.log 2 := by
  rw [pairBonusExt_of_not_pos (fun h => h.2.2.1.ne' hw)]
  exact pairBonus_two_inactive hq1 hq2 hq4 hp2 hw hd

private lemma pairBonusExt_two_light {q : ℝ} (hq1 : 1 < q) (hq2 : 2 < q) (hq4 : q ≤ 4)
    {p : Nat.Primes} (hp2 : p.val = 2) {F : Flag}
    (hw : F.w = 0) (hc : F.c = Real.log 2) (hd : F.d = 0) :
    pairBonusExt (freq q hq1) p F = (q - 2) * (Real.log 2 / 2) := by
  rw [pairBonusExt_of_not_pos (fun h => h.2.2.1.ne' hw)]
  exact pairBonus_two_light hq1 hq2 hq4 hp2 hw hc hd

/-- Verified lower bound on the `psi` gain at `v_2(c) = 4` long slot (`w = 3/2 * log 2`, `q = 11/4`). -/
private def gPsiV4 : ℝ := 0.50819

/-- Verified lower bound on the positive-weight `pairBonusExt` gain at `v_2(c) = 4` long slot. -/
private def gBonV4 : ℝ := 0.15561

/-- Combined averaged `p = 2` gain at `v_2(c) = 4` using short zero-weight + long positive-weight overlap. -/
def twoGainV4Ext : ℝ := 1.93904

private lemma gPsiV4_gain_le :
    (qPair - 1) * gPsiV4 ≤ 3 / 2 * Real.log (11 / 6) + 1 / 2 - 3 / 4 * Real.log 2 := by
  unfold qPair gPsiV4; beal_num

private lemma gPsiV4_cap_le :
    (qPair - 1) * gPsiV4 ≤ 2 * (1 - 1 / Real.sqrt qPair) * (3 / 2) := by
  unfold qPair gPsiV4; beal_num

private lemma wV4_bound_le :
    (3 : ℝ) / 2 ≤ Real.sqrt qPair * Real.exp (-(Real.log 2 / 2) / 2) * 2 := by
  unfold qPair; beal_num

private lemma gBonV4_le :
    (qPair - 1) * gBonV4 ≤ 3 / 4 - 3 / 2 * Real.log (11 / 8) := by
  unfold qPair gBonV4; beal_num

private lemma pairBonusExt_two_long_v4 {p : Nat.Primes} (hp2 : p.val = 2)
    {hq : 1 < qPair} {F : Flag}
    (hw : F.w = (3 : ℝ) / 2 * Real.log 2)
    (hc : F.c = 2 * Real.log 2) (hd : F.d = Real.log 2) :
    pairBonusExt (freq qPair hq) p F =
      ((3 : ℝ) / 4 - (3 : ℝ) / 2 * Real.log (11 / 8)) * Real.log 2 := by
  have hp_eq : p = twoPrime := Subtype.ext hp2
  subst hp_eq
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcond : PosPairCond (freq qPair hq) twoPrime F := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [freq, qPair, hw, hc, hd, twoPrime, Jets.threshold, Nat.cast_ofNat]
    all_goals norm_num; try linarith
  rw [pairBonusExt_of_pos hcond]
  have hwD : (pairBand twoPrime (freq qPair hq) hcond.1).width = (3 : ℝ) / 4 := by
    simp [pairBand, freq, qPair, twoPrime, Band.width]; norm_num
  have hlD : (pairBand twoPrime (freq qPair hq) hcond.1).len = Real.log (11 / 8) := by
    simp only [pairBand, freq, qPair, twoPrime, Nat.cast_ofNat, Band.len]
    congr 1; norm_num
  rw [hwD, hlD, hc, hw]
  simp only [twoPrime, Nat.cast_ofNat]
  ring

private lemma psi_two_long_v4 {hq : 1 < qPair} {F : Flag}
    (hw : F.w = (3 : ℝ) / 2 * Real.log 2)
    (hc : F.c = 2 * Real.log 2) (hd : F.d = Real.log 2) :
    F.psi (freq qPair hq) = (3 / 2 * Real.log (11 / 6) + 1 / 2) * Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let I := freq qPair hq
  let I₁ : Band := ⟨4 / 11, 2 / 3, by norm_num, by norm_num⟩
  let I₂ : Band := ⟨2 / 3, 1, by norm_num, by norm_num⟩
  have hI_eq : (I : Set ℝ) = (I₁ : Set ℝ) ∪ (I₂ : Set ℝ) := by
    change Set.Ico I.lo I.hi = Set.Ico (4 / 11 : ℝ) (2 / 3) ∪ Set.Ico (2 / 3 : ℝ) 1
    rw [show I.lo = (4 : ℝ) / 11 by simp [I, freq, qPair],
      show I.hi = (1 : ℝ) by simp [I, freq]]
    exact (Set.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (I₁ : Set ℝ) (I₂ : Set ℝ) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h1.2.not_ge h2.1
  have hf1 : Set.EqOn (fun u => min F.w (min (2 * F.c / u - F.w) (F.d / u)))
      (fun _ => (3 : ℝ) / 2 * Real.log 2) (I₁ : Set ℝ) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 11) hu.1
    have hu1 : u ≤ 2 / 3 := hu.2.le
    have h1 : F.w ≤ F.d / u := by
      rw [hw, hd, le_div_iff₀ hu0]; nlinarith
    have h2 : F.w ≤ 2 * F.c / u - F.w := by
      rw [hw, hc, le_sub_iff_add_le, le_div_iff₀ hu0]; nlinarith
    dsimp only; rw [min_eq_left (le_min h2 h1), hw]
  have hf2 : Set.EqOn (fun u => min F.w (min (2 * F.c / u - F.w) (F.d / u)))
      (fun u => Real.log 2 * u⁻¹) (I₂ : Set ℝ) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 / 3) hu.1
    have hu_lo : 2 / 3 ≤ u := hu.1
    have hu_hi : u ≤ 1 := hu.2.le
    have hinv_le : u⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hu0 (by norm_num)]; linarith
    have hinv_ge : 1 ≤ u⁻¹ := (one_le_inv₀ hu0).mpr hu_hi
    have h1 : F.d / u ≤ F.w := by rw [hw, hd, div_eq_mul_inv]; nlinarith
    have h2 : F.d / u ≤ 2 * F.c / u - F.w := by
      rw [hw, hc, hd, div_eq_mul_inv, div_eq_mul_inv]; nlinarith
    dsimp only; rw [min_eq_right h2, min_eq_right h1, hd, div_eq_mul_inv]
  have hint1 : MeasureTheory.IntegrableOn (fun _ : ℝ => (3 : ℝ) / 2 * Real.log 2)
      (I₁ : Set ℝ) Profile.logHaar :=
    MeasureTheory.integrableOn_const I₁.logHaar_lt_top.ne
  have hint2 : MeasureTheory.IntegrableOn (fun u : ℝ => Real.log 2 * u⁻¹)
      (I₂ : Set ℝ) Profile.logHaar :=
    I₂.integrable_inv.const_mul (Real.log 2)
  change (∫ u in (I : Set ℝ), min F.w (min (2 * F.c / u - F.w) (F.d / u)) ∂Profile.logHaar) = _
  rw [hI_eq, MeasureTheory.setIntegral_union hdisj I₂.measurableSet
    (hint1.congr_fun hf1.symm I₁.measurableSet)
    (hint2.congr_fun hf2.symm I₂.measurableSet),
    MeasureTheory.setIntegral_congr_fun I₁.measurableSet hf1,
    MeasureTheory.setIntegral_congr_fun I₂.measurableSet hf2,
    MeasureTheory.setIntegral_const, I₁.logHaar_real, smul_eq_mul,
    MeasureTheory.integral_const_mul, I₂.integral_inv]
  have hl1 : I₁.len = Real.log (11 / 6) := by
    simp only [I₁, Band.len]
    congr 1; norm_num
  have hw2 : I₂.width = 1 / 2 := by
    simp only [I₂, Band.width]; norm_num
  rw [hl1, hw2]
  ring

/-! ### Local `Shape.square` predicate carrying explicit `p = 2` bonus -/

private inductive LocalPairExt (s : Shape) (p : Nat.Primes) (q : ℝ)
    (x : PadicAlgCl p.val) (gain bonus : ℝ) : Prop where
  | base (h : s.Local p q x gain) (hb : bonus = 0) : LocalPairExt s p q x gain bonus
  | two_inactive (hs : s = .square) (hp2 : p.val = 2) {m : ℝ}
      (h : JExact x m (m - 2)) (hm : 2 ≤ |m|)
      (hg : gain = -1) (hb : bonus = (q - 2) / (q - 1)) : LocalPairExt s p q x gain bonus
  | two_light_short (hs : s = .square) (hp2 : p.val = 2)
      (h : JBound (x - Shape.ε true) 3 2)
      (hg : gain = 2) (hb : bonus = (q - 2) / (2 * (q - 1))) : LocalPairExt s p q x gain bonus
  | two_active_long_v4 (hs : s = .square) (hp2 : p.val = 2) (hqq : q = qPair)
      (h : JBound (x - Shape.ε false) 3 2)
      (hg : gain = 1 + gPsiV4) (hb : bonus = gBonV4) : LocalPairExt s p q x gain bonus

private lemma wronskian' {p : ℕ} [Fact p.Prime] {s : Shape} {w z : PadicAlgCl p} {t D g : ℝ}
    (hw : s.Root w) (hz : JExact z t (t - D))
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|) (j : Jet p) :
    VBound p (s.row w z 0 * j.D (s.row w z 1) -
      s.row w z 1 * j.D (s.row w z 0)) (2 * min 0 t + g) := by
  rw [Shape.row_zero, Shape.row_one]
  have hmin := min_le_left 0 t
  have hmin' := min_le_right 0 t
  have hwlock : j.Proxy w 0 (-s.vd p) :=
    ⟨hw.jet.bound.der_val, by rw [sub_zero]; exact hw.jet.der j⟩
  have hvlock : j.Proxy (s.vel w) 0 (-s.vd p) :=
    ⟨hw.jet_vel.der_val, by rw [sub_zero]; exact hw.jet_vel.der j⟩
  have hz' := j.proxy hz.val.bound
  have hx := (Jet.Proxy.one.mono hmin).sub (hz'.mono hmin')
  have hy := (hwlock.mono (show -s.vd p + min 0 t ≤ _ by linarith)).add
    (hvlock.mul (hz'.mono hmin'))
  have herr := (hx.val.coe.mul hy.err).sub_min (hy.val.coe.mul hx.err)
  have hmain := hw.val_det.coe.bound.mul (hz.der j)
  apply ((herr.mono (show 2 * min 0 t + g ≤ _ from le_min (by linarith) (by linarith))).add
    (hmain.mono ?_)).congr
  · simp only [Shape.det, PadicComplex.coe_eq, map_sub, map_add, map_mul, map_one]
    ring
  · rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hg'; linarith
    · rw [abs_of_nonpos h] at hg'; linarith

private lemma localBridge_pair {s : Shape} {p : Nat.Primes} {q : ℝ}
    (hq : 1 < q) (hq2 : 2 < q) (hq4 : q ≤ 4)
    {w z t : PadicAlgCl p.val} {d b : ℝ}
    (hw : s.Root w) (hz : z ^ s.n = t) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    (h : LocalPairExt s p q t d b) :
    s.corr w z ≤ s.vd p.val * Real.log p.val ∧
    ∃ F : Flag,
      F.FitsLocal (s.row w z) ∧
      Credible F (s.penalty F) q hq (d * Real.log p.val - 2 * s.corr w z) ∧
      (q - 1) * (b * Real.log p.val) ≤ pairBonusExt (freq q hq) p F ∧
      (0 < F.w → F.cross (s.row w z) ≠ 0) ∧
      (p.val ≠ s.n → ‖t - 1‖ = 1 → ‖t + 1‖ = 1 →
        b = 0 ∧ d ≤ 0 ∧ (d = 0 → F.Null)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have hl : 0 < Real.log (p.val : ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hqm : 0 < q - 1 := by linarith
  cases h with
  | base hloc hb =>
    obtain ⟨hc, F, hfits, hcred, hcr, hnull⟩ :=
      Cyclic.localBridge s p q hq w z t d hw hz ht0 ht1 htm1 hloc
    refine ⟨hc, F, hfits, hcred, ?_, hcr, fun hn h1 h2 => ⟨hb, hnull hn h1 h2⟩⟩
    rw [hb, zero_mul, mul_zero]
    exact pairBonusExt_nonneg (freq q hq) p F
  | @two_inactive hs hp2 m hx hm hg hb =>
    subst hs; subst hg; subst hb; subst t
    have hV2 : VExact p.val ((Shape.square.n : ℕ) : PadicAlgCl p.val) 1 := by
      simpa [Shape.n, hp2] using (VExact.two (p := p.val))
    have hJz : JExact z (m / 2) (m / 2 - 3) := by
      have h' := hx.of_pow hV2
      simp only [Shape.n, Nat.cast_ofNat] at h'
      rwa [show m / 2 - 2 - 1 = m / 2 - 3 by ring] at h'
    have h1z : VExact p.val (1 - z) (min 0 (m / 2)) := by
      rw [sub_eq_add_neg]
      rcases le_or_gt 0 m with hm0 | hm0
      · rw [abs_of_nonneg hm0] at hm
        rw [min_eq_left (by linarith)]
        exact VExact.one.add_of_lt hJz.val.neg.bound (by linarith)
      · rw [abs_of_neg hm0] at hm
        rw [min_eq_right (by linarith), add_comm]
        exact hJz.val.neg.add_of_lt VExact.one.bound (by linarith)
    have hrow1 : VBound p.val (Shape.square.row w z 1) (min 0 (m / 2)) := by
      rw [Shape.row_one]
      have h1 := hw.jet.val.bound.add_min (hw.jet_vel.val.mul hJz.val.bound)
      rwa [zero_add] at h1
    let F0 := Shape.bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    have hpiv : F0.pivot (Shape.square.row w z) = Shape.square.row w z 0 := by
      simp [F0, Shape.bare, Flag.pivot, Flag.β]
    have hcrs : F0.cross (Shape.square.row w z) = Shape.square.row w z 1 := by
      simp [F0, Shape.bare, Flag.cross, Flag.α]
    have hcorr : Shape.square.corr w z = 0 := by
      have hc := Shape.corr_eq (s := .square) hJz.val (by rwa [hpiv]) (by rwa [hcrs])
      simpa using hc
    have hwr : ∀ j : Jet p.val, VBound p.val
        (Shape.square.row w z 0 * j.D (Shape.square.row w z 1) -
          Shape.square.row w z 1 * j.D (Shape.square.row w z 0))
        (2 * min 0 (m / 2) + (-1)) := by
      refine wronskian' hw hJz ?_ ?_
      · simp [Shape.vd, Shape.wild, Shape.n, hp2]
      · simp only [Shape.vd, Shape.wild, Shape.n, hp2, ↓reduceIte, abs_div]
        norm_num; linarith
    have hsl : JBound (F0.slope (Shape.square.row w z)) 0 (-1) := by
      rw [Flag.slope, hcrs, hpiv]
      exact JBound.of_wronskian h1z hrow1 (by norm_num) hwr
    let F : Flag := { F0 with
      d := -Real.log (p.val : ℝ)
      d_le := neg_nonpos.mpr hl.le }
    refine ⟨by rw [hcorr]; simp [Shape.vd, Shape.wild, Shape.n, hp2]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)], F, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by change F0.pivot (Shape.square.row w z) ≠ 0; rw [hpiv]; simpa [Shape.row] using h1z.ne, ?_⟩
      change JBound (F0.slope _) (0 / _) ((-Real.log p.val) / _)
      rw [zero_div, neg_div, div_self hl.ne']
      exact hsl
    · exact Credible.zero hq _ rfl F.d_le (by rw [hcorr]; dsimp [F]; linarith)
    · have hbon := pairBonusExt_two_inactive hq hq2 hq4 hp2 (F := F) rfl (by simp [F, hp2])
      rw [hbon, hp2, Nat.cast_ofNat]
      field_simp [hqm.ne']; exact le_rfl
    · intro h0; exact (lt_irrefl 0 h0).elim
    · intro hn _ _; exact (hn (by simp [Shape.n, hp2])).elim
  | @two_light_short hs hp2 hx hg hb =>
    subst hs; subst hg; subst hb; subst t
    have ht_lt : Shape.square.vd p.val < (3 : ℝ) - Shape.square.wild p.val := by
      simp [Shape.vd, Shape.wild, Shape.n, hp2]; norm_num
    have ht' : (0 : ℝ) < 3 - Shape.square.wild p.val :=
      (Shape.square.vd_nonneg p.val).trans_lt ht_lt
    obtain ⟨x', F0, M', htr, hx'⟩ := Shape.exists_near_target hw
      (by rw [show (3 : ℝ) - 1 = 2 by norm_num]; exact hx) (sub_pos.mp ht')
    have hsl0 := htr.slope hw hx' ht_lt
    have hpv := htr.content.jet.val.add_of_lt (htr.pivot_err hw hx').val
      ((Shape.square.vf_le p.val true).trans_lt ht_lt)
    have hu := (Shape.exact_target htr.pow).val.add_of_lt hx'.val ht'
    rw [add_sub_cancel] at hpv hu
    have hcorr : Shape.square.corr w z = Real.log (p.val : ℝ) := by
      have hc := (hsl0.val.mono (Shape.square.depth_pos p.val true ht_lt).le).mul hpv.bound
      rw [Flag.slope, div_mul_cancel₀ _ hpv.ne, zero_add] at hc
      have hce := Shape.corr_eq (s := .square) hu hpv hc
      simpa [Shape.vf, Shape.vd, Shape.wild, Shape.n, hp2] using hce
    have hsl : JBound (F0.slope (Shape.square.row w z)) 1 0 := by
      have hdep : Shape.square.depth p.val true 3 = 1 := by
        simp [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, hp2]; norm_num
      rw [hdep] at hsl0
      simpa using hsl0
    let F : Flag := { Shape.bare F0.mat F0.det with
      c := Real.log (p.val : ℝ)
      d := 0
      c_nonneg := hl.le
      d_le := hl.le }
    refine ⟨by rw [hcorr]; simp [Shape.vd, Shape.wild, Shape.n, hp2], F, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by change F0.pivot (Shape.square.row w z) ≠ 0; exact hpv.ne, ?_⟩
      change JBound (F0.slope _) (Real.log p.val / Real.log p.val) (0 / Real.log p.val)
      rw [div_self hl.ne', zero_div]
      exact hsl
    · exact Credible.zero hq _ rfl le_rfl (by rw [hcorr]; dsimp [F]; linarith)
    · have hbon := pairBonusExt_two_light hq hq2 hq4 hp2 (F := F) rfl (by simp [F, hp2]) rfl
      rw [hbon, hp2, Nat.cast_ofNat]
      field_simp [hqm.ne']; exact le_rfl
    · intro h0; exact (lt_irrefl 0 h0).elim
    · intro hn _ _; exact (hn (by simp [Shape.n, hp2])).elim
  | @two_active_long_v4 hs hp2 hqq hx hg hb =>
    subst hs; subst hqq; subst hg; subst hb; subst t
    have hl2_eq : Real.log (p.val : ℝ) = Real.log 2 := by rw [hp2, Nat.cast_ofNat]
    have ht_lt : Shape.square.vd p.val < (3 : ℝ) - Shape.square.wild p.val := by
      simp [Shape.vd, Shape.wild, Shape.n, hp2]; norm_num
    have ht' : (0 : ℝ) < 3 - Shape.square.wild p.val :=
      (Shape.square.vd_nonneg p.val).trans_lt ht_lt
    obtain ⟨x', F0, M', htr, hx'⟩ := Shape.exists_near_target hw
      (by rw [show (3 : ℝ) - 1 = 2 by norm_num]; exact hx) (sub_pos.mp ht')
    have hsl0 := htr.slope hw hx' ht_lt
    have hpv := htr.content.jet.val.add_of_lt (htr.pivot_err hw hx').val
      ((Shape.square.vf_le p.val false).trans_lt ht_lt)
    have hu := (Shape.exact_target htr.pow).val.add_of_lt hx'.val ht'
    rw [add_sub_cancel] at hpv hu
    have hcorr : Shape.square.corr w z = Real.log 2 / 2 := by
      have hc := (hsl0.val.mono (Shape.square.depth_pos p.val false ht_lt).le).mul hpv.bound
      rw [Flag.slope, div_mul_cancel₀ _ hpv.ne, zero_add] at hc
      have hce := Shape.corr_eq (s := .square) hu hpv hc
      simpa [Shape.vf, Shape.vd, Shape.wild, Shape.n, hp2, div_eq_inv_mul] using hce
    have hsl : JBound (F0.slope (Shape.square.row w z)) 2 1 := by
      have hdep : Shape.square.depth p.val false 3 = 2 := by
        simp [Shape.depth, Shape.vf, Shape.vd, Shape.wild, Shape.n, hp2]; norm_num
      rw [hdep] at hsl0
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hsl0
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let F : Flag := { Shape.bare F0.mat F0.det with
      w := (3 : ℝ) / 2 * Real.log 2
      c := 2 * Real.log 2
      d := Real.log 2
      w_nonneg := by positivity
      c_nonneg := by positivity
      d_le := by linarith }
    have hpen : Shape.square.penalty F = Real.log 2 / 2 := by
      have hsame : Shape.square.penalty F = Shape.square.penalty F0 := rfl
      rw [hsame, htr.penalty]; rfl
    have hcross_ne : F.cross (Shape.square.row w z) ≠ 0 := by
      intro h0
      have hmul : M' * F.cross (Shape.square.row w z) = (z - x') * Shape.square.det w := by
        change M' * ((F0.α 0 : PadicAlgCl p.val) * Shape.square.row w z 1 -
          (F0.α 1 : PadicAlgCl p.val) * Shape.square.row w z 0) = _
        rw [Shape.row_zero, Shape.row_one, mul_sub, ← mul_assoc, ← mul_assoc,
          ← htr.left, ← htr.right, Shape.det]
        ring
      rw [h0, mul_zero] at hmul
      rcases mul_eq_zero.mp hmul.symm with hzx | hdet
      · have heq : z = x' := sub_eq_zero.mp hzx
        exact htm1 (heq ▸ htr.pow)
      · exact hw.val_det.ne hdet
    refine ⟨by rw [hcorr]; simp [Shape.vd, Shape.wild, Shape.n, hp2]; linarith, F, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by change F0.pivot (Shape.square.row w z) ≠ 0; exact hpv.ne, ?_⟩
      change JBound (F0.slope _) ((2 * Real.log 2) / Real.log p.val) (Real.log 2 / Real.log p.val)
      rw [hl2_eq, mul_div_cancel_right₀ _ hl2.ne', div_self hl2.ne']
      exact hsl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [psi_two_long_v4 (F := F) rfl rfl rfl, hpen, hcorr, hl2_eq]
        dsimp only [F]
        nlinarith [gPsiV4_gain_le]
      · intro _; rw [hpen]; linarith
      · rw [hpen]; dsimp only [F]; nlinarith [wV4_bound_le]
      · rw [hcorr, hl2_eq]; dsimp only [F]; nlinarith [gPsiV4_cap_le]
    · rw [pairBonusExt_two_long_v4 hp2 (F := F) rfl rfl rfl, hl2_eq]
      nlinarith [gBonV4_le]
    · intro _; exact hcross_ne
    · intro hn _ _; exact (hn (by simp [Shape.n, hp2])).elim

/-! ### Replay of `BridgeFrame`, `BridgeStability`, `BridgeBounds`, `Bridge` with `pairBonus` -/

section BridgePair

private def lift' {K : Type} [Field K] [NumberField K] (x : Fin 2 → 𝓞 K) : Fin 2 → K :=
  fun i => x i

private def orbit' {K : Type} [Field K] [NumberField K] {ι : Type}
    (v : ι → Fin 2 → 𝓞 K) (i : ι) : Prop :=
  ∀ τ : Gal(K/ℚ), ∃ j, ∀ k, (v j k : K) = τ (v i k)

private lemma exists_balanced' {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    (s : Shape) (z : ι → Fin 2 → K) (hz : ∀ j, z j 0 ≠ 0) (i : ι)
    (hor : ∀ τ : Gal(K/ℚ), ∃ j, τ (z i 1 / z i 0) = z j 1 / z j 0) :
    ∃ v : ℕ → ι → Fin 2 → 𝓞 K, (∀ n, orbit' (v n) i) ∧
      (∀ n j, ∃ a : K, lift' (v n j) = a • z j) ∧
      ∀ j (σ : K →+* ℂ), Tendsto (fun n : ℕ => size s σ (lift' (v n j)) / (n : ℝ) ^ 2)
        atTop (𝓝 1) := by
  let t (j : ι) := z j 1 / z j 0
  let u (j : ι) := ![1, t j]
  let f (x : ℂ) := (sqrt (s.Q ![1, x]))⁻¹
  have hf (x : ℂ) : f (conj x) = f x := by
    have h : ![1, conj x] = fun k => conj (![1, x] k) := by
      funext k; fin_cases k <;> simp
    simp only [f, h, Shape.Q_conj]
  obtain ⟨h, v, hv, hm, hc⟩ := exists_balancing t u f hf
  have he (n : ℕ) (j : ι) : lift' (v n j) = h n (t j) • u j := funext (hv n j)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro n τ
    obtain ⟨j, hj : τ (t i) = t j⟩ := hor τ
    refine ⟨j, fun k => ?_⟩
    rw [hv, hv, map_mul, hm, hj]
    fin_cases k <;> simp [u, hj]
  · intro n j
    use h n (t j) * (z j 0)⁻¹
    rw [he, mul_smul]
    congr 1; funext k
    fin_cases k <;> simp [u, t, hz, div_eq_inv_mul]
  · intro j σ
    let B := size s σ (u j)
    have hp : 0 < B := size_pos _ _ (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)
    have hf' : f (σ (t j)) = (sqrt B)⁻¹ := by
      have hu : ![1, σ (t j)] = fun k => σ (u j k) := by funext k; fin_cases k <;> simp [u]
      dsimp only [f]; rw [hu]; rfl
    have h' := ((hc j σ).norm.pow 2).mul_const B
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hf', inv_pow,
      sq_sqrt hp.le, inv_mul_cancel₀ hp.ne'] at h'
    refine h'.congr fun n => ?_
    rw [norm_mul, norm_inv, Complex.norm_natCast, he, size_smul]
    dsimp only [B]; ring

private def outer' {K : Type} [Field K] (σ : K →+* ℂ) (y : Fin 2 → K) (r t : Fin 2) : ℂ :=
  conj (σ (y r)) * σ (y t)

private lemma outer'_eq {K : Type} [Field K] (s : Shape) (σ : K →+* ℂ)
    {y z : Fin 2 → K} (hy : y ≠ 0) (h : ∃ a : K, z = a • y) (r t : Fin 2) :
    outer' σ z r t = (size s σ z : ℂ) * (outer' σ y r t / (size s σ y : ℂ)) := by
  obtain ⟨a, rfl⟩ := h
  have hn : (size s σ y : ℂ) ≠ 0 := by exact_mod_cast (size_pos s σ hy).ne'
  rw [size_smul, Complex.ofReal_mul, mul_assoc, mul_div_cancel₀ _ hn,
    Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [outer', Pi.smul_apply, smul_eq_mul, map_mul]; ring

private def gram' {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    (σ : K →+* ℂ) (v : ι → Fin 2 → 𝓞 K) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + Matrix.of (fun r t => ∑ j, outer' σ (lift' (v j)) r t)

private def scale' (L : ℝ) (n : ℕ) := L⁻¹ * ((n : ℝ) ^ 2)⁻¹

private def rebate' {K : Type} [Field K] (s : Shape) (y : Fin 2 → K) (σ : K →+* ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  log ‖M.det‖ / 2 - log (size s σ y)

private lemma tendsto_mean' {ι : Type} [Fintype ι] [Nonempty ι] {f : ℕ → ι → ℝ} {a : ℝ}
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 a)) :
    Tendsto (fun n => 𝔼 i, f n i) atTop (𝓝 a) := by
  suffices Tendsto (fun n => 𝔼 i, f n i) atTop (𝓝 (𝔼 _i : ι, a)) by
    rwa [Finset.expect_const Finset.univ_nonempty] at this
  simp only [Finset.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ (fun i _ => h i)).div_const _

private theorem stable_le_pair {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] (hsi : SpectralInequalityPairExt)
    (s : Shape) (band : Band) (F : FinPlace K → Flag) {y : Fin 2 → K} {L : ℝ}
    (hy : Framed s y L) (hstable : Stable band F)
    (hf : ∀ᶠ v in cofinite, (F v).Null) (hfits : ∀ v, (F v).Fits v y) :
    wsum (fun v => (F v).psi band + pairBonusExt band v.resPrime (F v) -
        (F v).w * s.penalty (F v)) ≤
      band.width * (ht s y + log L + 2 * band.len + 4 * theta band) := by
  obtain ⟨hL, ι, _, z, ⟨i, rfl⟩, hz, hor, hs⟩ := hy
  have hz' (j) : z j ≠ 0 := Function.ne_iff.mpr ⟨0, hz j⟩
  obtain ⟨u, hor', hu, hc⟩ := exists_balanced' s z hz i hor
  have hpos : ∀ᶠ n in atTop, 0 < scale' L n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold scale'; positivity
  have htgram (σ : K →+* ℂ) :
      Tendsto (fun n => (scale' L n : ℂ) • gram' σ (u n)) atTop (𝓝 s.target) := by
    refine tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun t => ?_
    have hi : Tendsto (fun n : ℕ => ((n : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [Function.comp_def] using (h.pow 2).ofReal
    have ho (j : ι) :
        Tendsto (fun n : ℕ => ((n : ℂ) ^ 2)⁻¹ * outer' σ (lift' (u n j)) r t) atTop
          (𝓝 (outer' σ (z j) r t / (size s σ (z j) : ℂ))) := by
      rw [← one_mul (_ / _), ← Complex.ofReal_one]
      refine (((hc j σ).ofReal).mul_const _).congr fun n => ?_
      rw [outer'_eq s σ (hz' j) (hu n j)]; push_cast; ring
    have h := ((hi.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) r t)).add
      (tendsto_finsetSum Finset.univ (fun j _ => ho j))).const_mul (L : ℂ)⁻¹
    rw [zero_mul, zero_add, show ∑ j, outer' σ (z j) r t / (size s σ (z j) : ℂ) =
      L * s.target r t from hs σ r t, inv_mul_cancel_left₀ (by exact_mod_cast hL.ne')] at h
    simpa only [← Finset.mul_sum, ← mul_add, Matrix.smul_apply, scale', gram', Matrix.add_apply,
      Matrix.of_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast, mul_assoc] using h
  have hh (σ) := s.tendsto_fees hpos (htgram σ)
  have hl : Tendsto (fun n => wsum (fun v => (F v).psi band + pairBonusExt band v.resPrime (F v) -
        (F v).w * (𝔼 σ, (F v).fee (gram' σ (u n)))))
      atTop (𝓝 (wsum fun v => (F v).psi band + pairBonusExt band v.resPrime (F v) -
        (F v).w * s.penalty (F v))) := by
    refine tendsto_wsum (fun v => ?_) ?_
    · exact tendsto_const_nhds.sub ((tendsto_mean' (fun σ => (hh σ).2 (F v))).const_mul _)
    filter_upwards [hf] with v hv
    simp [hv.psi_eq_zero, hv.1, pairBonusExt_null band v.resPrime hv]
  have hr : Tendsto (fun n => 𝔼 σ, rebate' s (lift' (u n i)) σ (gram' σ (u n)))
      atTop (𝓝 (log L)) := by
    refine tendsto_mean' fun σ => ?_
    have h' := (((hh σ).1).sub ((hc i σ).log one_ne_zero)).add_const (log L)
    rw [log_one, sub_zero, zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [(hc i σ).eventually_ne one_ne_zero] with n hn
    rw [div_ne_zero_iff] at hn
    rw [rebate', scale', log_div hn.1 hn.2, log_mul (inv_ne_zero hL.ne') (inv_ne_zero hn.2),
      log_inv, log_inv]; ring
  have hne_ev : ∀ᶠ n in atTop, lift' (u n i) ≠ 0 := by
    obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
    filter_upwards [(hc i σ).eventually_ne one_ne_zero] with n hn he
    exact hn (by simp [he, size, Shape.Q])
  refine le_of_tendsto_of_tendsto hl
    ((((hr.const_add _).add_const _).add_const _).const_mul _) ?_
  filter_upwards [hne_ev] with n hn
  obtain ⟨a, ha⟩ := hu n i
  have ha' : a ≠ 0 := fun he => hn (by rw [ha, he, zero_smul])
  have hht : ht s (lift' (u n i)) = ht s (z i) := by rw [ha, ht_smul s ha' (hz' i)]
  rw [← hht]
  choose jj hjj using hor' n
  let e := Fintype.equivFin ι
  let M := Matrix.of (Sum.elim (u n ∘ ⇑e.symm) (fun _ : Fin 2 => 0))
  let inp : Spectral.Input K := {
    band
    x := u n i
    x_ne_zero := fun h => hn (by rw [h]; rfl)
    flag := F
    fits := fun v => by change (F v).Fits v (lift' (u n i)); rw [ha]; exact (hfits v).smul ha'
    stable := hstable
    finite := eventually_cofinite.mp hf
    m := Fintype.card ι
    L := M
    slot := fun τ => .inl (e (jj τ))
    slot_eq := fun τ k => by simpa [M] using hjj τ k
    Ldummy := fun _ _ => rfl
  }
  have hXi (σ) : inp.Xi σ = gram' σ (u n) := by
    unfold Spectral.Input.Xi gram'
    dsimp only; congr 1; ext r t
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simpa [inp, M, outer', lift'] using e.symm.sum_comp (fun j => outer' σ (lift' (u n j)) r t)
  have hb := hsi inp
  have hfb : Function.HasFiniteSupport (fun v : FinPlace K => pairBonusExt band v.resPrime (F v)) :=
    (eventually_cofinite.mp hf).subset (fun v hv hnull => hv (pairBonusExt_null band v.resPrime hnull))
  have hct := total_wsum (f := fun v => (F v).psi band + pairBonusExt band v.resPrime (F v) -
      (F v).w * inp.S v) ((inp.finite_psi.add hfb).sub (inp.finite_w.mul_left inp.S))
  have htot := hct.add ((total_wsum inp.finite_δ).mul (2 * band.width))
  have he (v) : ((F v).psi band + pairBonusExt band v.resPrime (F v) - (F v).w * inp.S v) +
      2 * band.width * inp.δ v =
      (F v).psi band + localBonusExt inp v + 2 * band.width * inp.δ v - (F v).w * inp.S v := by
    simp [localBonusExt, inp]; ring
  have he' := (htot.congr he).eq
  rw [wsum] at he'
  rw [BoundPairExt] at hb
  dsimp only [inp] at hb he'
  rw [he'] at hb
  unfold rebate' ht
  rw [Finset.expect_sub_distrib]
  have hS (v) : inp.S v = 𝔼 σ, (F v).fee (gram' σ (u n)) := by simp [Spectral.Input.S, inp, hXi]
  simp_rw [← hS, ← hXi]
  change _ + 2 * band.width * wsum (fun v => delta v (lift' (u n i))) ≤ _ at hb
  unfold Spectral.Input.j at hb
  linear_combination hb

private lemma log_step' {x : ℝ} (hx : 0 < x) :
    log (x + 1) - log x ≤ (x⁻¹ + (x + 1)⁻¹) / 2 := by
  rw [← log_div (by positivity) hx.ne']
  refine (self_le_sinh_iff.mpr (log_nonneg ((one_le_div hx).mpr (by linarith)))).trans ?_
  rw [sinh_log (by positivity)]
  exact le_of_eq (by field_simp; ring)

private lemma euler_lower' : 0.57713 ≤ eulerMascheroniConstant := by
  let f (n : ℕ) := (harmonic n : ℝ) - log n - (n : ℝ)⁻¹ / 2
  have h : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    simpa using tendsto_harmonic_sub_log.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).div_const 2)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 32] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hh : 4.058495 ≤ (harmonic 32 : ℝ) := by norm_num
    have hl := log_pow (2 : ℝ) 5; norm_num at hl
    dsimp only [f]; rw [Nat.cast_ofNat]; linarith only [hh, hl, log_two_lt_d9]
  | succ n hn ih =>
    refine ih.trans ?_
    have hn' : 0 < n := by omega
    dsimp only [f]; rw [harmonic_succ]; push_cast
    linear_combination log_step' (x := n) (by positivity)

private lemma log_lower' : 1.83787 ≤ log (2 * π) := by
  have h : log ((2 : ℝ) ^ 37 * (1 + 0.08743)) ≤ log ((2 * π) ^ 14) :=
    log_le_log (by positivity)
      ((show _ ≤ (6.28318 : ℝ) ^ 14 by norm_num).trans
        (pow_le_pow_left₀ (by positivity) (by linarith [pi_gt_d6]) _))
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  linarith only [h, log_two_gt_d9, le_log_one_add_of_nonneg (x := 0.08743) (by norm_num)]

private lemma budget_lower' {q : ℝ} (hq : 1 < q) :
    2 * (freq q hq).len + 4 * theta (freq q hq) ≤ budget q := by
  simp [freq, Band.len, theta, budget]
  rw [log_mul (by positivity) (by positivity), log_exp]
  linarith only [log_lower', euler_lower']

private lemma width_eq' {q : ℝ} (hq : 1 < q) : (freq q hq).width = q - 1 := by
  simp [freq, Band.width]

private def depth' {K : Type} [Field K] [NumberField K]
    (A : Flag) (y : Fin 2 → K) (v : FinPlace K) : ℝ :=
  -log (v.abv (A.cross y)) - delta v y

private lemma depth'_nonneg {K : Type} [Field K] [NumberField K]
    (A : Flag) {y : Fin 2 → K} (hA : A.cross y ≠ 0) (v : FinPlace K) :
    0 ≤ depth' A y v :=
  sub_nonneg.mpr (neg_le_neg (log_le_log (v.abv.pos hA) (A.abv_cross_le ..)))

private lemma total_depth' {K : Type} [Field K] [NumberField K]
    (s : Shape) (A : Flag) {y : Fin 2 → K} (hA : A.cross y ≠ 0) (hy : y ≠ 0) :
    ∃ D, Weighted.Total (depth' A y) D ∧ D ≤ ht s y / 2 + s.penalty A := by
  refine ⟨_, (total_log (A.cross y)).neg.sub (total_wsum (finite_delta y)), ?_⟩
  have h (σ : K →+* ℂ) : log ‖σ (A.cross y)‖ ≤ log (size s σ y) / 2 + s.penalty A := by
    have hw : ‖σ (A.cross y)‖ ^ 2 ≤ s.Q (fun k => A.α k) * size s σ y := by
      rw [A.map_cross]; exact s.wedge_le (fun i => A.α i) (fun i => σ (y i))
    have hl := log_le_log (pow_pos (norm_pos_iff.mpr ((map_ne_zero σ).mpr hA)) 2) hw
    rw [log_pow, log_mul (s.Q_pos A.α_ne_zero).ne' (size_pos s σ hy).ne', Nat.cast_ofNat] at hl
    rw [s.penalty_eq]
    linear_combination hl / 2
  have he := Finset.expect_le_expect (s := Finset.univ) (fun σ _ => h σ)
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_div] at he
  unfold ht; linarith only [he]

private lemma depth'_ge {K : Type} [Field K] [NumberField K]
    (A B : Flag) {y z : Fin 2 → K} (hA : A.cross y ≠ 0) (hz : z ≠ 0)
    (ha : A.cross z = 0) (hb : B.cross z = 0) (v : FinPlace K) (hf : B.Fits v y) :
    B.c ≤ depth' A y v := by
  let a : Fin 2 → K := fun i => A.α i
  have hz' : z = A.pivot z • a := funext fun i => by
    simpa only [ha, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, a] using A.coords z i
  have hp : A.pivot z ≠ 0 := fun he => hz (by rw [hz', he, zero_smul])
  rw [hz', B.cross_smul] at hb
  have hu (i) : (A.α i : K) = B.pivot a * B.α i := by
    simpa only [show B.cross a = 0 from (mul_eq_zero.mp hb).resolve_left hp,
      zero_mul, add_zero] using B.coords a i
  have he : A.cross y = B.pivot a * B.cross y := by
    rw [Flag.cross, hu, hu, mul_assoc, mul_assoc, ← mul_sub, Flag.cross]
  have hx : v.abv (A.cross y) ≤ v.abv (B.cross y) := by
    have hc (i) : v.abv (a i) ≤ 1 :=
      v.isNonarchimedean.apply_intCast_le_one (map_zero_le v.abv 1) (map_one v.abv) v.abv.map_neg
    rw [he, map_mul]
    exact mul_le_of_le_one_left (v.abv.nonneg _) ((B.abv_pivot_le ..).trans (max_le (hc _) (hc _)))
  have hl := log_le_log (v.abv.pos hA) (hx.trans hf.abv_cross)
  rw [log_mul (by positivity) (v.abv.pos hf.1).ne', log_exp] at hl
  rw [depth', hf.delta_eq]; linear_combination hl

private lemma small_bound' {q H W : ℝ} (hq : 1 < q) (hH : 8 ≤ H)
    (hW : W ≤ sqrt q * H + 2 * (q - 1)) :
    2 * (1 - 1 / sqrt q) * W ≤ (q - 1) * H := by
  obtain ⟨r, hr, hr', hrq⟩ : ∃ r : ℝ, r = sqrt q ∧ 1 < r ∧ q = r ^ 2 :=
    ⟨_, rfl, (lt_sqrt zero_le_one).mpr (by linarith), (sq_sqrt (by linarith)).symm⟩
  have hr0 : 0 < r := by linarith
  rw [← hr, hrq] at hW ⊢
  rw [one_sub_div hr0.ne', ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hr0]
  have : 0 < r - 1 := by linarith
  linear_combination 2 * (r - 1) * hW + (r - 1) ^ 2 * r * hH + 4 * (r - 1) ^ 2 * hr'.le

private lemma admissible_bound_pair {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K]
    {s : Shape} {q : ℝ} {hq : 1 < q} {y : Fin 2 → K}
    {F : FinPlace K → Flag} {g bv : FinPlace K → ℝ}
    (h : Admissible s q hq y F g) (hsi : SpectralInequalityPairExt)
    {H L G B : ℝ} (hy : Framed s y L) (hH : 8 ≤ H) (hh : ht s y ≤ H)
    (hg : Weighted.Total g G) (hB : Weighted.Total bv B)
    (hb_le : ∀ v, (q - 1) * bv v ≤ pairBonusExt (freq q hq) v.resPrime (F v)) :
    G + B ≤ H + max B (log L + budget q) := by
  have hq' : 0 < q - 1 := sub_pos.mpr hq
  let W := wsum (fun v => (F v).w)
  have hw : Weighted.Total (fun v => (F v).w) W :=
    total_wsum' (h.finite.mono fun v hv => hv.1)
  rcases le_or_gt W (sqrt q * H + 2 * (q - 1)) with hW | hW
  · have hG : G ≤ H := le_of_mul_le_mul_left
      (((hg.mul _).le (hw.mul _) (fun v => (h.credible v).bound_g)).trans
        (small_bound' hq hH hW)) hq'
    linarith [le_max_left B (log L + budget q)]
  have hstab : Stable (freq q hq) F := by
    refine ⟨W / 2 - sqrt q * (H / 2), ?_, fun z hz => ?_⟩
    · rw [width_eq']; linarith only [hW]
    let f v := if (F v).cross z = 0 then (F v).w else 0
    have hft : Weighted.Total f (wsum f) := total_wsum' (by
      filter_upwards [h.finite] with v hv; simp [f, hv.1])
    have hle : wsum f ≤ sqrt q * (H / 2) := by
      let S : Set (FinPlace K) := {v | (F v).cross z = 0 ∧ 0 < (F v).w}
      have ho (v) (hv : v ∉ S) : f v ≤ 0 := by
        dsimp only [f]; split
        · exact not_lt.mp (fun hp => hv ⟨by assumption, hp⟩)
        · exact le_rfl
      by_cases hem : ¬ S.Nonempty
      · have hH' : 0 ≤ H := by linarith
        exact (hft.le total_zero (fun v => ho v (fun hv => hem ⟨v, hv⟩))).trans (by positivity)
      have hfin : S.Finite :=
        (eventually_cofinite.mp h.finite).subset (fun v hv hn => hv.2.ne' hn.1)
      obtain ⟨w0, ⟨hw0, hp0⟩, hw0'⟩ :=
        Set.exists_min_image S (fun v => s.penalty (F v)) hfin (not_not.mp hem)
      obtain ⟨D, hD, hDle⟩ := total_depth' s (F w0) (h.cross w0 hp0) hy.ne_zero
      let σ := s.penalty (F w0)
      refine (hft.le (hD.mul (sqrt q * exp (-σ / 2))) ?_).trans ?_
      · intro v
        have hd := depth'_nonneg (F w0) (h.cross w0 hp0) v
        by_cases hv : v ∈ S
        · simp only [f, hv.1, ↓reduceIte]
          refine (h.credible v).bound_w.trans ?_
          have := (F v).c_nonneg
          gcongr
          · exact hw0' v hv
          · exact depth'_ge _ _ (h.cross w0 hp0) hz hw0 hv.1 v (h.fits v)
        exact (ho v hv).trans (by positivity)
      · rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
        have hσ := (h.credible w0).nonneg hp0
        have hexp : exp (-σ / 2) * (H / 2 + σ) ≤ H / 2 := by
          have hH' : 4 ≤ H := by linarith
          have hH'' : 0 ≤ H := by linarith
          rw [neg_div, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
          linear_combination (σ / 4) * hH' + (H / 2) * add_one_le_exp (σ / 2)
        exact le_trans (mul_le_mul_of_nonneg_left (hDle.trans (by gcongr)) (exp_pos _).le) hexp
    apply (sub_le_sub_left hle (W / 2)).trans
    apply le_of_eq
    rw [← ((hw.div 2).sub hft).eq]
    exact finsum_congr fun v => by dsimp only [f]; split <;> ring
  have hu := stable_le_pair hsi s (freq q hq) F hy hstab h.finite h.fits
  rw [width_eq'] at hu
  apply le_of_mul_le_mul_left _ hq'
  have hgb := ((hg.add hB).mul (q - 1)).le (total_wsum' (f := fun v =>
      (F v).psi (freq q hq) + pairBonusExt (freq q hq) v.resPrime (F v) -
        (F v).w * s.penalty (F v)) (by
      filter_upwards [h.finite] with v hv
      simp [hv.1, hv.psi_eq_zero, pairBonusExt_null _ _ hv]))
    (fun v => by
      have h1 := (h.credible v).gain
      have h2 := hb_le v
      linarith)
  refine (hgb.trans hu).trans ?_
  apply mul_le_mul_of_nonneg_left _ hq'.le
  linear_combination hh + budget_lower' hq + le_max_right B (log L + budget q)

attribute [local instance] Bridge.qbar_alg Bridge.qbar_algClosure

private lemma exists_field' {S : Set Qbar} (h : S.Finite) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (f : K →+* Qbar), S ⊆ Set.range f := by
  have := h.to_subtype
  let K := FiniteGaloisIntermediateField.adjoin ℚ S
  have hK : NumberField K := NumberField.of_module_finite ℚ K
  exact ⟨K, inferInstance, hK, K.isGalois, K.toIntermediateField.val.toRingHom,
    fun x hx => ⟨⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ S hx⟩, rfl⟩⟩

private lemma totally_complex' {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor; intro v
  exact ⟨v.embedding, fun hv => (h.map v.embedding).conj_ne (RingHom.congr_fun hv w), v.mk_embedding⟩

private lemma lp_pos' {K : Type} [Field K] [NumberField K] (v : FinPlace K) :
    0 < log (v.resPrime.val : ℝ) :=
  log_pos (by exact_mod_cast v.resPrime.property.one_lt)

private lemma total_primes' (K : Type) [Field K] [NumberField K]
    {g : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) :
    Weighted.Total (fun v : FinPlace K => g v.resPrime * log (v.resPrime.val : ℝ)) (primeSum g) :=
  total_resPrime K (hg.mul_left (fun p => log p.val))

private lemma total_two' (K : Type) [Field K] [NumberField K] (c : ℝ) :
    Weighted.Total (fun v : FinPlace K =>
      (if v.resPrime.val = 2 then c else 0) * log (v.resPrime.val : ℝ)) (c * log 2) := by
  let g : Nat.Primes → ℝ := fun p => if p.val = 2 then c else 0
  have hf : g.HasFiniteSupport :=
    (Set.finite_singleton twoPrime).subset (fun p hp => by
      dsimp only [Function.mem_support, g] at hp
      have h2 : p.val = 2 := by by_contra h; simp [h] at hp
      exact Subtype.ext h2)
  have h := total_primes' K hf
  rw [primeSum, finsum_eq_single _ twoPrime (fun p hp => by
    have h2 : p.val ≠ 2 := fun h => hp (Subtype.ext h)
    simp [g, h2])] at h
  simpa [g, twoPrime] using h

private lemma global_pair_square_framed
    (w : Qbar) (R : Finset Qbar) {ι : Type} [Fintype ι] [Nonempty ι]
    (a b : ι → Qbar) (q A Lmax : ℝ) (g : Nat.Primes → ℝ)
    (hw : Shape.square.Root w)
    (hr : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) (hab : ∀ i, a i / b i ∈ R)
    (hfr_ex : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (f : K →+* Qbar) (w' : K), f w' = w →
      ∃ L : ℝ, L ≤ Lmax ∧ ∀ z : K, f (z ^ Shape.square.n) ∈ R →
        Framed .square (Shape.square.row w' z) L)
    (hq : 1 < q) (hq2 : 2 < q) (hq4 : q ≤ 4)
    (hg : g.HasFiniteSupport)
    (hA : ∀ i (σ : Qbar →+* ℂ), log (‖σ (a i)‖ + ‖σ (b i)‖) ≤ A)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d bon : ι → ℝ,
        (∀ i, LocalPairExt .square p q (σ (a i) / σ (b i)) (d i) (bon i) ∧
          Shape.square.padMin (σ (a i)) (σ (b i)) ≤ 0 ∧
          bon i ≤ (if p.val = 2 then (q - 2) / (q - 1) else 0) ∧
          (p.val ≠ 2 → bon i = 0)) ∧
        Fintype.card ι * g p ≤
          ∑ i, (d i + bon i + Shape.square.padMin (σ (a i)) (σ (b i))))
    (hbig : 9 ≤ A) :
    primeSum g ≤ A + log 2 +
      max ((q - 2) / (q - 1) * log 2) (log Lmax + budget q) := by
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (a i / b i) Shape.square.n_pos
  obtain ⟨K, _, _, _, f, hf⟩ := exists_field'
    ((((Set.finite_range a).union (Set.finite_range b)).union (Set.finite_range z)).insert w)
  obtain ⟨w', rfl⟩ := hf (Set.mem_insert _ _)
  choose a' ha using fun i => hf (show a i ∈ _ from .inr (.inl (.inl ⟨i, rfl⟩)))
  choose b' hb using fun i => hf (show b i ∈ _ from .inr (.inl (.inr ⟨i, rfl⟩)))
  choose z' he using fun i => hf (show z i ∈ _ from .inr (.inr ⟨i, rfl⟩))
  have hw' : Shape.square.Root w' := f.injective (by simpa [Shape.Root] using hw)
  have : IsTotallyComplex K := totally_complex' hw'
  have hz' (i) : z' i ^ Shape.square.n = a' i / b' i :=
    f.injective (by rw [map_pow, he, hz, map_div₀, ha, hb])
  have hm (i) : f (a' i / b' i) ∈ R := by rw [map_div₀, ha, hb]; exact hab i
  have hr' (i) : a' i / b' i ≠ 0 ∧ a' i / b' i ≠ 1 ∧ a' i / b' i ≠ -1 := by
    obtain ⟨h₀, h₁, h₂⟩ := hr _ (hm i)
    exact ⟨fun h => h₀ (by rw [h, map_zero]), fun h => h₁ (by rw [h, map_one]),
      fun h => h₂ (by rw [h, map_neg, map_one])⟩
  obtain ⟨L, hL_le, hfr⟩ := hfr_ex K f w' rfl
  have hframe (i) := hfr (z' i) (by rw [hz']; exact hm i)
  have hdelta : Shape.square.delta = log 2 := by
    simp [Shape.delta, Shape.e]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hl' (v : FinPlace K) : ∃ d bon : ι → ℝ,
      (∀ i, LocalPairExt .square v.resPrime q (v.embedding (a' i) / v.embedding (b' i)) (d i) (bon i) ∧
        Shape.square.padMin (v.embedding (a' i)) (v.embedding (b' i)) ≤ 0 ∧
        bon i ≤ (if v.resPrime.val = 2 then (q - 2) / (q - 1) else 0) ∧
        (v.resPrime.val ≠ 2 → bon i = 0)) ∧
      Fintype.card ι * g v.resPrime ≤
        ∑ i, (d i + bon i + Shape.square.padMin (v.embedding (a' i)) (v.embedding (b' i))) := by
    obtain ⟨τ, hτ⟩ := Emb.exists_comp_eq f v.embedding
    obtain ⟨d, bon, h1, h2⟩ := hl v.resPrime τ
    refine ⟨d, bon, ?_, ?_⟩
    · intro i; simpa only [← hτ, RingHom.comp_apply, ha, hb] using h1 i
    · simpa only [← hτ, RingHom.comp_apply, ha, hb] using h2
  choose d bon hdb hsum using hl'
  let pay (i : ι) (v : FinPlace K) : ℝ :=
    (d v i + bon v i + Shape.square.padMin (v.embedding (a' i)) (v.embedding (b' i))) *
      log (v.resPrime.val : ℝ)
  have hpay_ev (i : ι) : ∀ᶠ v in cofinite, pay i v ≤ 0 := by
    have ⟨ha0, hb0⟩ := div_ne_zero_iff.mp (hr' i).1
    have hp : ∀ᶠ v : FinPlace K in cofinite, v.resPrime.val ≠ 2 := by
      simpa [eventually_cofinite] using FinPlace.finite_resPrime K 2
    filter_upwards [hp,
      (Place.eventually_iff_fin.mp (Place.eventually_one ha0)),
      (Place.eventually_iff_fin.mp (Place.eventually_one hb0)),
      (Place.eventually_iff_fin.mp (Place.eventually_one (sub_ne_zero.mpr (hr' i).2.1))),
      (Place.eventually_iff_fin.mp (Place.eventually_one
        (show a' i / b' i + 1 ≠ 0 by simpa only [← sub_neg_eq_add, ne_eq, sub_eq_zero] using (hr' i).2.2)))] with
      v hv hva hvb h1 h2
    have hva' : ‖v.embedding (a' i)‖ = 1 := by rw [v.norm_embedding]; exact hva
    have hvb' : ‖v.embedding (b' i)‖ = 1 := by rw [v.norm_embedding]; exact hvb
    have h1' : ‖v.embedding (a' i / b' i) - 1‖ = 1 := by
      rw [← map_one v.embedding, ← map_sub, v.norm_embedding]; exact h1
    have h2' : ‖v.embedding (a' i / b' i) + 1‖ = 1 := by
      rw [← map_one v.embedding, ← map_add, v.norm_embedding]; exact h2
    have hloc := localBridge_pair hq hq2 hq4 (hw'.map v.embedding)
      (by rw [← map_pow v.embedding, hz' i]) ((map_ne_zero _).mpr (hr' i).1)
      (by rw [← map_one v.embedding]; exact v.embedding.injective.ne (hr' i).2.1)
      (by simpa using v.embedding.injective.ne (hr' i).2.2)
      (by rw [map_div₀]; exact (hdb v i).1)
    obtain ⟨_, _, _, _, _, _, hnull⟩ := hloc
    obtain ⟨hb0', hd0', _⟩ := hnull hv h1' h2'
    have hpad : Shape.square.padMin (v.embedding (a' i)) (v.embedding (b' i)) = 0 := by
      simp [Shape.padMin, padVal, hva', hvb']
    simp only [pay, hb0', hpad, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hd0' (lp_pos' v).le
  have hsingle (i : ι) (G : ℝ) (hG : Weighted.Total (pay i) G) :
      G ≤ A + log 2 + max ((q - 2) / (q - 1) * log 2) (log L + budget q) := by
    have hh (v : FinPlace K) := localBridge_pair hq hq2 hq4 (hw'.map v.embedding)
      (by rw [← map_pow v.embedding, hz' i]) ((map_ne_zero _).mpr (hr' i).1)
      (by rw [← map_one v.embedding]; exact v.embedding.injective.ne (hr' i).2.1)
      (by simpa using v.embedding.injective.ne (hr' i).2.2)
      (by rw [map_div₀]; exact (hdb v i).1)
    choose F hfits hcred hbon hcr hnull using fun v => (hh v).2
    have hfinF : ∀ᶠ v in cofinite, (F v).Null := by
      have ⟨ha0, hb0⟩ := div_ne_zero_iff.mp (hr' i).1
      have hp : ∀ᶠ v : FinPlace K in cofinite, v.resPrime.val ≠ 2 := by
        simpa [eventually_cofinite] using FinPlace.finite_resPrime K 2
      filter_upwards [hp, hG.eventually,
        (Place.eventually_iff_fin.mp (Place.eventually_one ha0)),
        (Place.eventually_iff_fin.mp (Place.eventually_one hb0)),
        (Place.eventually_iff_fin.mp (Place.eventually_one (sub_ne_zero.mpr (hr' i).2.1))),
        (Place.eventually_iff_fin.mp (Place.eventually_one
          (show a' i / b' i + 1 ≠ 0 by simpa only [← sub_neg_eq_add, ne_eq, sub_eq_zero] using (hr' i).2.2)))] with
        v hv hp0 hva hvb h1 h2
      have hva' : ‖v.embedding (a' i)‖ = 1 := by rw [v.norm_embedding]; exact hva
      have hvb' : ‖v.embedding (b' i)‖ = 1 := by rw [v.norm_embedding]; exact hvb
      have h1' : ‖v.embedding (a' i / b' i) - 1‖ = 1 := by
        rw [← map_one v.embedding, ← map_sub, v.norm_embedding]; exact h1
      have h2' : ‖v.embedding (a' i / b' i) + 1‖ = 1 := by
        rw [← map_one v.embedding, ← map_add, v.norm_embedding]; exact h2
      obtain ⟨hb0', _, hn'⟩ := hnull v hv h1' h2'
      have hpad : Shape.square.padMin (v.embedding (a' i)) (v.embedding (b' i)) = 0 := by
        simp [Shape.padMin, padVal, hva', hvb']
      simp only [pay, hb0', hpad, add_zero] at hp0
      exact hn' ((mul_eq_zero.mp hp0).resolve_right (lp_pos' v).ne')
    have hAdm : Admissible .square q hq (Shape.square.row w' (z' i)) F
        (fun v => d v i * log (v.resPrime.val : ℝ) -
          2 * Shape.square.corr (v.embedding w') (v.embedding (z' i))) := by
      refine ⟨fun v => ?_, fun v hv he => ?_, hcred, hfinF⟩
      · rw [Flag.fits_iff]; simpa only [Shape.map_row] using hfits v
      · apply hcr v hv
        simpa only [Flag.map_cross, Shape.map_row, map_zero] using congrArg v.embedding he
    have hb0 := (div_ne_zero_iff.mp (hr' i).1).2
    have hz0 : z' i ≠ 0 := fun h => (hr' i).1 (by rw [← hz' i, h, zero_pow Shape.square.n_pos.ne'])
    have haeq : z' i ^ 2 * b' i = a' i := (eq_div_iff hb0).mp (by simpa [Shape.n] using hz' i)
    let corrF (v : FinPlace K) := Shape.square.corr (v.embedding w') (v.embedding (z' i))
    let contF (v : FinPlace K) := Shape.square.padMin (v.embedding (a' i)) (v.embedding (b' i))
    set Cval := 2 * wsum (fun v => delta v (Shape.square.row w' (z' i))) -
      (2 / (Shape.square.n : ℝ)) * (-𝔼 σ : K →+* ℂ, log ‖σ (b' i)‖)
    have hC_hd := (total_wsum (finite_delta (Shape.square.row w' (z' i)))).mul 2
    have hC_ev : Weighted.Total (fun v => contF v * log (v.resPrime.val : ℝ) + 2 * corrF v) Cval :=
      (hC_hd.sub ((total_log (b' i)).mul (2 / (Shape.square.n : ℝ)))).congr (fun v => by
        have hce : corrF v = log (max 1 (v.abv (z' i))) + delta v (Shape.square.row w' (z' i)) := by
          dsimp only [corrF]; rw [Shape.corr, ← Shape.square.map_row, ← Shape.square.map_row]
          simp [delta, sub_eq_add_neg]
        have hhp := lp_pos' v
        have hcte : contF v * log (v.resPrime.val : ℝ) =
            -log (v.abv (b' i)) - 2 * log (max 1 (v.abv (z' i))) := by
          dsimp only [contF]; rw [← haeq, Shape.padMin, Shape.n, padVal, padVal,
            show (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, one_mul,
            v.norm_embedding, v.norm_embedding, map_mul, map_pow,
            log_mul (pow_ne_zero 2 (v.abv.pos hz0).ne') (v.abv.pos hb0).ne', log_pow]
          push_cast
          rcases le_total 1 (v.abv (z' i)) with h | h
          · rw [max_eq_right h, min_eq_left]
            · rw [div_mul_cancel₀ _ hhp.ne']; ring
            · gcongr; exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (log_nonneg h))
          · rw [max_eq_left h, log_one, min_eq_right]
            · rw [div_mul_cancel₀ _ hhp.ne']; ring
            · gcongr
              exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
                (log_nonpos (v.abv.nonneg _) h))
        rw [show (2 : ℝ) / (Shape.square.n : ℝ) = 1 by simp [Shape.n], one_mul, hce, hcte]
        ring)
    have hht : ht .square (Shape.square.row w' (z' i)) ≤ A + log 2 - Cval := by
      have harch (σ : K →+* ℂ) :
          log (size .square σ (Shape.square.row w' (z' i))) + log ‖σ (b' i)‖ ≤ log 2 + A := by
        have hp_b : 0 < ‖σ (b' i)‖ := by simp [hb0]
        have hea : ‖σ (a' i)‖ = ‖σ (z' i)‖ ^ 2 * ‖σ (b' i)‖ := by
          rw [← haeq, map_mul, map_pow, norm_mul, norm_pow]
        simp only [size, Shape.map_row]
        rw [Shape.square.Q_row (hw'.map σ),
          log_mul Shape.square.D_pos.ne' (by positivity),
          add_assoc, ← log_mul (by positivity) hp_b.ne',
          show (1 + ‖σ (z' i)‖ ^ 2) * ‖σ (b' i)‖ = ‖σ (a' i)‖ + ‖σ (b' i)‖ by rw [hea]; ring,
          ← Shape.square.delta_eq, hdelta]
        obtain ⟨τ, rfl⟩ := Emb.exists_comp_eq f σ
        have hAt := hA i τ
        rw [← ha i, ← hb i] at hAt
        dsimp only [RingHom.comp_apply]
        linarith
      have he_exp := Finset.expect_le Finset.univ_nonempty fun σ _ => harch σ
      rw [Finset.expect_add_distrib] at he_exp
      unfold ht; dsimp only [Cval]; rw [show (2 : ℝ) / (Shape.square.n : ℝ) = 1 by simp [Shape.n], one_mul]
      linarith only [he_exp]
    have hCle : Cval ≤ 2 * log 2 := by
      have h2 := total_two' K 2
      refine (hC_ev.le h2 fun v => ?_).trans (by ring_nf; exact le_rfl)
      have hc1 := mul_nonpos_of_nonpos_of_nonneg (hdb v i).2.1 (lp_pos' v).le
      have hc2 := (hh v).1
      dsimp only [contF, corrF]
      by_cases hv2 : v.resPrime.val = 2
      · simp only [hv2, ↓reduceIte, Shape.vd, Shape.wild, Shape.n, Nat.cast_ofNat] at hc1 hc2 ⊢; linarith
      · simp only [hv2, ↓reduceIte, zero_mul, Shape.vd, Shape.wild, Shape.n] at hc1 hc2 ⊢; linarith
    have hH : 8 ≤ A + log 2 - Cval := by linarith only [hCle, hbig, log_two_lt_d9]
    let bv (v : FinPlace K) := bon v i * log (v.resPrime.val : ℝ)
    have hbv_fin : ∀ᶠ v in cofinite, bv v = 0 := by
      have hp : ∀ᶠ v : FinPlace K in cofinite, v.resPrime.val ≠ 2 := by
        simpa [eventually_cofinite] using FinPlace.finite_resPrime K 2
      filter_upwards [hp] with v hv
      simp [bv, (hdb v i).2.2.2 hv]
    have hB_tot := total_wsum' hbv_fin
    have hB_le : wsum bv ≤ (q - 2) / (q - 1) * log 2 :=
      hB_tot.le (total_two' K ((q - 2) / (q - 1))) fun v =>
        mul_le_mul_of_nonneg_right (hdb v i).2.2.1 (lp_pos' v).le
    have hgb_tot : Weighted.Total
        (fun v => d v i * log (v.resPrime.val : ℝ) - 2 * corrF v) (G - Cval - wsum bv) := by
      refine ((hG.sub hC_ev).sub hB_tot).congr fun v => ?_
      dsimp only [pay, contF, corrF, bv]; ring
    have hbd := admissible_bound_pair hAdm spectral_inequality_pairExt (hframe i) hH hht hgb_tot hB_tot
      (fun v => hbon v)
    have hmax := max_le_max_right (log L + budget q) hB_le
    linarith only [hbd, hmax]
  have hgtot := total_primes' K hg
  have hpay_zero (i : ι) : ∀ᶠ v in cofinite, pay i v = 0 := by
    filter_upwards [hgtot.eventually, eventually_all.mpr hpay_ev] with v hv hn
    have hpos : (Fintype.card ι : ℝ) * (g v.resPrime * log (v.resPrime.val : ℝ)) ≤
        ∑ j, pay j v := by
      simp only [pay, ← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsum v) (lp_pos' v).le
    rw [hv, mul_zero] at hpos
    have hs0 : ∑ j, pay j v = 0 := le_antisymm (Finset.sum_nonpos fun j _ => hn j) hpos
    exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hn j).mp hs0 i (Finset.mem_univ i)
  have hpt (i : ι) := total_wsum' (hpay_zero i)
  have havg : primeSum g ≤ A + log 2 +
      max ((q - 2) / (q - 1) * log 2) (log L + budget q) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Fintype.card ι)
    refine ((hgtot.mul _).le (Weighted.Total.sum (s := Finset.univ) fun i _ => hpt i) fun v => ?_).trans ?_
    · simp only [pay, ← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsum v) (lp_pos' v).le
    · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hsingle i _ (hpt i)
  obtain ⟨i0⟩ : Nonempty ι := inferInstance
  have hL_pos : 0 < L := (hframe i0).1
  refine havg.trans ?_
  gcongr

end BridgePair

/-! ### Extended `Shape.square` master inequality at `qPair = 11 / 4` -/

/-- Hypothesis providing a `Shape.square` framing of size `L ≤ 2` on inverse-stable quartics `R`. -/
def HasSquareFrameTwo : Prop :=
  ∀ (w : Qbar) (R : Finset Qbar),
    Shape.square.Root w → inverseStable w R →
    (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) → R.card ≤ 4 →
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (f : K →+* Qbar) (w' : K), f w' = w →
      ∃ L : ℝ, L ≤ 2 ∧ ∀ z : K, f (z ^ Shape.square.n) ∈ R →
        Framed .square (Shape.square.row w' z) L

private lemma one_lt_qPair : (1 : ℝ) < qPair := by norm_num [qPair]
private lemma two_lt_qPair : (2 : ℝ) < qPair := by norm_num [qPair]
private lemma qPair_le_four : qPair ≤ (4 : ℝ) := by norm_num [qPair]

private lemma budget_qPair_le : log 4 + budget qPair ≤ 0.63959 := by
  unfold qPair budget; beal_num

private lemma bonus_le_budget_qPair : (qPair - 2) / (qPair - 1) * log 2 ≤ log 4 + budget qPair := by
  unfold qPair budget; beal_num

private lemma log2_budget_le_bonus_qPair :
    log 2 + budget qPair ≤ (qPair - 2) / (qPair - 1) * log 2 := by
  unfold qPair budget; beal_num

private lemma oddRate_qPair_4_ge : (0.54619 : ℝ) ≤ oddRate qPair 4 := by
  unfold oddRate qPair Shape.score; beal_num

private lemma hasPrimeSum_finset' (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℝ) :
    HasPrimeSum (fun p : Nat.Primes => if (p : ℕ) ∈ S then f (p : ℕ) else 0)
      (∑ p ∈ S, f p * log (p : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simpa using HasPrimeSum.zero
  | @insert a s has ih =>
    have ha : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.sum_insert has]
    refine HasPrimeSum.congr ((HasPrimeSum.single ha (f a)).add (ih hs)) fun p => ?_
    by_cases hpa : (p : ℕ) = a <;> simp [hpa, has]

private lemma padMin_zero' {p : ℕ} [hp : Fact p.Prime] {X Y : ℤ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hcop : X.natAbs.Coprime Y.natAbs)
    {r s : PadicAlgCl p} (hr : r ^ 2 = (X : PadicAlgCl p)) (hs : s ^ 2 = (Y : PadicAlgCl p)) :
    Shape.square.padMin r s = 0 := by
  have hVr : padVal r = (padicValInt p X : ℝ) / 2 :=
    (VExact.of_pow (hr ▸ VExact.intCast hX) (by decide)).padVal
  have hVs : padVal s = (padicValInt p Y : ℝ) / 2 :=
    (VExact.of_pow (hs ▸ VExact.intCast hY) (by decide)).padVal
  simp only [Shape.padMin, Shape.n, hVr, hVs]; norm_num
  have hor : padicValInt p X = 0 ∨ padicValInt p Y = 0 := by
    rw [padicValInt, padicValInt]
    by_cases hdx : p ∣ X.natAbs
    · exact Or.inr (padicValNat.eq_zero_of_not_dvd fun h =>
        hp.out.not_dvd_one (hcop ▸ Nat.dvd_gcd hdx h))
    · exact Or.inl (padicValNat.eq_zero_of_not_dvd hdx)
  rcases hor with hx | hy
  · rw [hx]; simp [div_nonneg (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [hy]; simp [div_nonneg (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]

private lemma posPair_sum_master_core {a b c : ℕ} {Lmax : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Targets.Full 4 a) (fb : Targets.Full 4 b) (fc : Targets.Full 4 c) (hc42 : 2 ^ 42 ≤ c)
    (hfr_all : ∀ (w : Qbar) (R : Finset Qbar),
      Shape.square.Root w → inverseStable w R →
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) → R.card ≤ 4 →
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
        (f : K →+* Qbar) (w' : K), f w' = w →
        ∃ L : ℝ, L ≤ Lmax ∧ ∀ z : K, f (z ^ Shape.square.n) ∈ R →
          Framed .square (Shape.square.row w' z) L) :
    (∑ p ∈ c.primeFactors.erase 2,
        oddRate qPair (c.factorization p) * (c.factorization p : ℝ) * log (p : ℝ))
      + (if c.factorization 2 = 4 then twoGainV4Ext
          else twoGain qPair (c.factorization 2) +
            if c.factorization 2 = 0 then (3 : ℝ) / 7 else 0) * log 2
      ≤ log (sqrt (a : ℝ) + sqrt (b : ℝ)) + log 2 +
          max ((qPair - 2) / (qPair - 1) * log 2) (log Lmax + budget qPair) := by
  let X : ℤ := (a : ℤ)
  let Y : ℤ := -(b : ℤ)
  have hX : X ≠ 0 := by omega
  have hY : Y ≠ 0 := by omega
  have hXY : X - Y = (c : ℤ) := by omega
  have hcop : X.natAbs.Coprime Y.natAbs := by simpa [X, Y] using hab
  obtain ⟨w, hw⟩ := Shape.square.exists_root Qbar
  obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_pow_nat_eq (X : Qbar) (n := 2) (by decide)
  obtain ⟨s0, hs0⟩ := IsAlgClosed.exists_pow_nat_eq (Y : Qbar) (n := 2) (by decide)
  have hX' : (X : Qbar) ≠ 0 := by exact_mod_cast hX
  have hY' : (Y : Qbar) ≠ 0 := by exact_mod_cast hY
  have hXYne : (X : Qbar) ≠ (Y : Qbar) := by
    intro h
    have : X = Y := by exact_mod_cast h
    omega
  set u : Qbar := r0 / s0
  have hu2 : u ^ 2 = (X : Qbar) / (Y : Qbar) := by simp [u, div_pow, hr0, hs0]
  set R : Finset Qbar := {u, -u, u⁻¹, -(u⁻¹)}
  have hR_stab : inverseStable w R := by
    intro t ht σ
    have hsu : σ u = u ∨ σ u = -u := sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hu2, map_div₀, map_intCast, map_intCast])
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases ht with rfl | rfl | rfl | rfl <;> rcases hsu with hs | hs <;> simp [hs]
  have hR_good : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    intro t ht
    have hbad : ∀ z : Qbar, (z ^ 2 = (X : Qbar) / (Y : Qbar) ∨ z ^ 2 = (Y : Qbar) / (X : Qbar)) →
        z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
      intro z hz; refine ⟨?_, ?_, ?_⟩
      · rintro rfl; norm_num at hz
        rcases hz with h | h <;> exact (div_ne_zero ‹_› ‹_›) h.symm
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
    · exact hbad u (Or.inl hu2)
    · exact hbad (-u) (Or.inl (by simpa using hu2))
    · exact hbad u⁻¹ (Or.inr (by rw [inv_pow, hu2, inv_div]))
    · exact hbad (-u⁻¹) (Or.inr (by rw [neg_sq, inv_pow, hu2, inv_div]))
  have hR_card : R.card ≤ 4 := by
    simp only [R]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  let aa : Bool → Qbar := fun i => bif i then r0 else -r0
  let bb : Bool → Qbar := fun _ => s0
  let twoTerm : ℝ :=
    if c.factorization 2 = 4 then twoGainV4Ext
    else twoGain qPair (c.factorization 2) +
      if c.factorization 2 = 0 then (3 : ℝ) / 7 else 0
  let g : Nat.Primes → ℝ := fun p =>
    (if (p : ℕ) ∈ c.primeFactors.erase 2
      then oddRate qPair (c.factorization (p : ℕ)) * (c.factorization (p : ℕ) : ℝ) else 0)
    + (if (p : ℕ) = 2 then twoTerm else 0)
  have hg_sum : HasPrimeSum g
      ((∑ p ∈ c.primeFactors.erase 2,
          oddRate qPair (c.factorization p) * (c.factorization p : ℝ) * log (p : ℝ))
        + twoTerm * log (2 : ℝ)) := by
    have h1 := hasPrimeSum_finset' (c.primeFactors.erase 2)
      (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
      (fun p => oddRate qPair (c.factorization p) * (c.factorization p : ℝ))
    have h2 := HasPrimeSum.single Nat.prime_two twoTerm
    simpa [g] using h1.add h2
  set A : ℝ := log (sqrt (a : ℝ) + sqrt (b : ℝ))
  have hsum_sq : sqrt (c : ℝ) ≤ sqrt (a : ℝ) + sqrt (b : ℝ) := by
    rw [sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have hc_eq : (c : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast he.symm
    nlinarith [sq_sqrt (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
      sq_sqrt (Nat.cast_nonneg b : (0 : ℝ) ≤ b), sqrt_nonneg (a : ℝ), sqrt_nonneg (b : ℝ)]
  have hbig : 9 ≤ A := (nine_le_log_of_pow42 hc42).trans
    (log_le_log (sqrt_pos.mpr (by exact_mod_cast (show 0 < c by omega))) hsum_sq)
  have hq37 : (qPair - 2) / (qPair - 1) = (3 : ℝ) / 7 := by norm_num [qPair]
  have hq314 : (qPair - 2) / (2 * (qPair - 1)) = (3 : ℝ) / 14 := by norm_num [qPair]
  have hglob := global_pair_square_framed w R aa bb qPair A Lmax g hw hR_good
    (fun i => by cases i <;> simp [aa, bb, R, u, neg_div])
    (hfr_all w R hw hR_stab hR_good hR_card)
    one_lt_qPair two_lt_qPair qPair_le_four hg_sum.fin
    (fun i σ => by
      have ha_n : ‖σ (aa i)‖ = sqrt (a : ℝ) := by
        have hsq : ‖σ (aa i)‖ ^ 2 = (a : ℝ) := by
          rw [← norm_pow, ← map_pow, show (aa i) ^ 2 = (X : Qbar) by cases i <;> simp [aa, hr0],
            map_intCast, Complex.norm_intCast, ← Int.cast_abs]; simp [X]
        rw [← hsq, sqrt_sq (norm_nonneg _)]
      have hb_n : ‖σ (bb i)‖ = sqrt (b : ℝ) := by
        have hsq : ‖σ (bb i)‖ ^ 2 = (b : ℝ) := by
          rw [← norm_pow, ← map_pow, show (bb i) ^ 2 = (Y : Qbar) from hs0,
            map_intCast, Complex.norm_intCast, ← Int.cast_abs]; simp [Y]
        rw [← hsq, sqrt_sq (norm_nonneg _)]
      rw [ha_n, hb_n])
    (fun p σ => by
      have : Fact p.val.Prime := ⟨p.property⟩
      have hpad (i : Bool) : Shape.square.padMin (σ (aa i)) (σ (bb i)) = 0 := by
        apply padMin_zero' hX hY hcop
        · rw [← map_pow]; cases i <;> simp [aa, hr0]
        · rw [← map_pow, show (bb i) ^ 2 = (Y : Qbar) from hs0, map_intCast]
      set x : PadicAlgCl p.val := σ r0 / σ s0
      have hx : x ^ 2 = (X : PadicAlgCl p.val) / (Y : PadicAlgCl p.val) := by
        rw [show x = σ u from (map_div₀ σ r0 s0).symm, ← map_pow, hu2,
          map_div₀, map_intCast, map_intCast]
      suffices ∃ d1 d2 b1 b2 : ℝ,
          LocalPairExt .square p qPair x d1 b1 ∧ LocalPairExt .square p qPair (-x) d2 b2 ∧
          b1 ≤ (if p.val = 2 then (qPair - 2) / (qPair - 1) else 0) ∧
          b2 ≤ (if p.val = 2 then (qPair - 2) / (qPair - 1) else 0) ∧
          (p.val ≠ 2 → b1 = 0 ∧ b2 = 0) ∧
          2 * g p ≤ (d1 + b1) + (d2 + b2) by
        obtain ⟨d1, d2, b1, b2, hl1, hl2, hb1, hb2, hbn, hsm⟩ := this
        refine ⟨fun i => bif i then d1 else d2, fun i => bif i then b1 else b2, ?_, ?_⟩
        · intro i
          refine ⟨?_, (hpad i).le, ?_, fun hn => ?_⟩
          · cases i
            · simpa only [aa, bb, Bool.cond_false, map_neg, neg_div] using hl2
            · simpa only [aa, bb, Bool.cond_true] using hl1
          · cases i <;> assumption
          · cases i <;> [exact (hbn hn).2; exact (hbn hn).1]
        · simp only [hpad, add_zero, Fintype.card_bool, Fintype.sum_bool, Bool.cond_true,
            Bool.cond_false, Nat.cast_ofNat]; linarith
      by_cases hp2 : p.val = 2
      · by_cases hd2 : 2 ∣ c
        · have hm4 : 4 ≤ c.factorization 2 := fc 2 Nat.prime_two hd2
          have hV2 : VExact p.val (2 : PadicAlgCl p.val) 1 := by
            simpa [hp2] using (VExact.two (p := p.val))
          have hYne : (Y : PadicAlgCl p.val) ≠ 0 := by exact_mod_cast hY
          have hpndY : ¬ p.val ∣ Y.natAbs := fun hdy =>
            Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd (by
              have : 2 ∣ b := by simpa [Y, hp2] using hdy
              simpa [X] using (show 2 ∣ a by omega)) (by simpa [hp2] using hdy))
          have hJY : JExact (Y : PadicAlgCl p.val) 0 (0 - 1) := by
            have hvy : padicValInt p.val Y = 0 := by
              rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hpndY
            simpa [hvy] using JExact.intCast (p := p.val) hY
          have hdiff : x ^ 2 - 1 = (c : PadicAlgCl p.val) / (Y : PadicAlgCl p.val) := by
            rw [hx, div_sub_one hYne]; congr 1; exact_mod_cast hXY
          have hvc : padicValNat p.val c = c.factorization 2 := by
            rw [hp2, Nat.padicValNat_def, Nat.factorization_def c Nat.prime_two]
          set m := c.factorization 2
          have hJT : JExact (c : PadicAlgCl p.val) (m : ℝ) ((m : ℝ) - 1) := by
            simpa [m, hvc] using JExact.natCast (p := p.val) (show c ≠ 0 by omega)
          have hJsq : JExact (x ^ 2 - 1) (m : ℝ) ((m : ℝ) - 1) := by
            rw [hdiff]; simpa using hJT.div_loss hJY
          have hm_r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
          have hpeel := hJsq.peel_sq_one hV2 (by linarith) (by linarith)
          have mk : ∀ {z : PadicAlgCl p.val}, JExact (z - 1) ((m : ℝ) - 1) ((m : ℝ) - 1 - 1) →
              ∃ d1 d2 b1 b2 : ℝ, LocalPairExt .square p qPair z d1 b1 ∧
                LocalPairExt .square p qPair (-z) d2 b2 ∧
                b1 ≤ (qPair - 2) / (qPair - 1) ∧ b2 ≤ (qPair - 2) / (qPair - 1) ∧
                2 * twoTerm ≤ (d1 + b1) + (d2 + b2) := by
            intro z hz
            have hzb : JBound (z - Shape.ε true) ((m : ℝ) - 1) ((m : ℝ) - 1 - 1) := by
              simpa [Shape.ε] using hz.bound
            have hnzb : JBound (-z - Shape.ε false) ((m : ℝ) - 1) ((m : ℝ) - 1 - 1) := by
              rw [show -z - Shape.ε false = -(z - 1) by simp [Shape.ε]; ring]; exact hz.neg.bound
            by_cases hm_eq4 : m = 4
            · have hzb4 : JBound (z - Shape.ε true) 3 2 := by
                rw [hm_eq4] at hzb; norm_num at hzb; exact hzb
              have hnzb4 : JBound (-z - Shape.ε false) 3 2 := by
                rw [hm_eq4] at hnzb; norm_num at hnzb; exact hnzb
              refine ⟨2, 1 + gPsiV4, (qPair - 2) / (2 * (qPair - 1)), gBonV4,
                LocalPairExt.two_light_short rfl hp2 hzb4 rfl rfl,
                LocalPairExt.two_active_long_v4 rfl hp2 rfl hnzb4 rfl rfl,
                by rw [hq314, hq37]; norm_num,
                by rw [hq37, gBonV4]; norm_num, ?_⟩
              simp only [twoTerm, show c.factorization 2 = 4 from hm_eq4, ↓reduceIte,
                twoGainV4Ext, gPsiV4, gBonV4, hq314]
              norm_num
            · have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
              have hshort : Shape.square.Local p qPair z
                  (2 + Shape.score qPair 0 ((m : ℝ) - 3) ((m : ℝ) - 4)) := by
                refine Shape.Local.active true ((m : ℝ) - 3) ((m : ℝ) - 4) hzb ?_ ?_ ?_ ?_ ?_ ?_
                all_goals try simp only [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.weightLog,
                  Shape.n, hp2, ↓reduceIte]
                all_goals linarith
              have hlong : Shape.square.Local p qPair (-z)
                  (1 + Shape.score qPair (log 2 / 2) ((m : ℝ) - 2) ((m : ℝ) - 3)) := by
                refine Shape.Local.active false ((m : ℝ) - 2) ((m : ℝ) - 3) hnzb ?_ ?_ ?_ ?_ ?_ ?_
                all_goals try simp only [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.weightLog,
                  Shape.n, hp2, ↓reduceIte, Bool.false_eq_true]
                all_goals linarith
              refine ⟨_, _, 0, 0, LocalPairExt.base hshort rfl, LocalPairExt.base hlong rfl,
                by rw [hq37]; norm_num, by rw [hq37]; norm_num, ?_⟩
              simp only [twoTerm, twoGain, show c.factorization 2 = m from rfl,
                show ¬ m ≤ 3 by omega, hm_eq4, show m ≠ 0 by omega, ↓reduceIte]
              linarith
          have hg2 : g p = twoTerm := by simp [g, hp2]
          rcases hpeel with ⟨hxm, _⟩ | ⟨hxp, _⟩
          · obtain ⟨d1, d2, b1, b2, h1, h2, hb1, hb2, hsm⟩ := mk hxm
            exact ⟨d1, d2, b1, b2, h1, h2, by simp [hp2, hb1], by simp [hp2, hb2],
              fun hn => (hn hp2).elim, by rw [hg2]; exact hsm⟩
          · have hnx : JExact (-x - 1) ((m : ℝ) - 1) ((m : ℝ) - 1 - 1) := by
              rw [show -x - 1 = -(x + 1) by ring]; exact hxp.neg
            obtain ⟨d1, d2, b1, b2, h1, h2, hb1, hb2, hsm⟩ := mk hnx
            rw [neg_neg] at h2
            exact ⟨d2, d1, b2, b1, h2, h1, by simp [hp2, hb2], by simp [hp2, hb1],
              fun hn => (hn hp2).elim, by rw [hg2]; linarith⟩
        · have hv0 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hd2
          have hV2 : VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 := by
            simpa [hp2] using (VExact.two (p := p.val))
          have hJsq : JExact (x ^ 2) ((padicValInt p.val X : ℝ) - padicValInt p.val Y)
              (((padicValInt p.val X : ℝ) - padicValInt p.val Y) - 1) := by
            rw [hx]; exact (JExact.intCast (p := p.val) hX).div_loss (JExact.intCast (p := p.val) hY)
          have hJx : JExact x (((padicValInt p.val X : ℝ) - padicValInt p.val Y) / 2)
              ((((padicValInt p.val X : ℝ) - padicValInt p.val Y) / 2) - 2) := by
            have h := hJsq.of_pow hV2
            simp only [Nat.cast_ofNat] at h
            rwa [show ((padicValInt p.val X : ℝ) - padicValInt p.val Y) / 2 - 1 - 1 =
              ((padicValInt p.val X : ℝ) - padicValInt p.val Y) / 2 - 2 by ring] at h
          have habs : (4 : ℝ) ≤ |(padicValInt p.val X : ℝ) - padicValInt p.val Y| := by
            have hpar : 2 ∣ a ∨ 2 ∣ b := by omega
            rcases hpar with h2a | h2b
            · have h2b : ¬ 2 ∣ b := fun h => Nat.prime_two.not_dvd_one (hab ▸ Nat.dvd_gcd h2a h)
              have hvx : 4 ≤ padicValInt p.val X := by
                rw [padicValInt, hp2, ← Nat.factorization_def _ Nat.prime_two]
                simpa [X] using fa 2 Nat.prime_two h2a
              have hvy : padicValInt p.val Y = 0 := by
                rw [padicValInt, hp2]; exact padicValNat.eq_zero_of_not_dvd (by simpa [Y] using h2b)
              have : (4 : ℝ) ≤ padicValInt p.val X := by exact_mod_cast hvx
              rw [hvy, Nat.cast_zero, sub_zero, abs_of_nonneg (by linarith)]; exact this
            · have h2a : ¬ 2 ∣ a := fun h => Nat.prime_two.not_dvd_one (hab ▸ Nat.dvd_gcd h h2b)
              have hvy : 4 ≤ padicValInt p.val Y := by
                rw [padicValInt, hp2, ← Nat.factorization_def _ Nat.prime_two]
                simpa [Y] using fb 2 Nat.prime_two h2b
              have hvx : padicValInt p.val X = 0 := by
                rw [padicValInt, hp2]; exact padicValNat.eq_zero_of_not_dvd (by simpa [X] using h2a)
              have : (4 : ℝ) ≤ padicValInt p.val Y := by exact_mod_cast hvy
              rw [hvx, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]; exact this
          have hm2 : 2 ≤ |((padicValInt p.val X : ℝ) - padicValInt p.val Y) / 2| := by
            rw [abs_div]; norm_num; linarith
          refine ⟨-1, -1, (qPair - 2) / (qPair - 1), (qPair - 2) / (qPair - 1),
            LocalPairExt.two_inactive rfl hp2 hJx hm2 rfl rfl,
            LocalPairExt.two_inactive rfl hp2 hJx.neg hm2 rfl rfl,
            by simp [hp2], by simp [hp2], fun hn => (hn hp2).elim, ?_⟩
          simp only [g, hp2, twoTerm, hv0, twoGain, ↓reduceIte, hq37,
            show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≤ 3 by decide, Finset.mem_erase]
          norm_num
      · by_cases hdp : p.val ∣ c
        · have hm4 : 4 ≤ c.factorization p.val := fc p.val p.property hdp
          set m := c.factorization p.val
          have hm_r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
          have hm_pos : (0 : ℝ) < m := by linarith
          have hpndY : ¬ p.val ∣ Y.natAbs := fun hdy => by
            have h2b : p.val ∣ b := by simpa [Y] using hdy
            have h2a : p.val ∣ a := (Nat.dvd_add_left h2b).mp (he.symm ▸ hdp)
            exact p.property.not_dvd_one (hab ▸ Nat.dvd_gcd h2a h2b)
          have hJT : JExact (c : PadicAlgCl p.val) (m : ℝ) ((m : ℝ) - 1) := by
            simpa [m, Nat.padicValNat_def, ← Nat.factorization_def c p.property] using
              JExact.natCast (p := p.val) (show c ≠ 0 by omega)
          have hJY : JExact (Y : PadicAlgCl p.val) 0 (0 - 1) := by
            have hvy : padicValInt p.val Y = 0 := by
              rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hpndY
            simpa [hvy] using JExact.intCast (p := p.val) hY
          have hYne : (Y : PadicAlgCl p.val) ≠ 0 := by exact_mod_cast hY
          have hJsq : JExact (x ^ 2 - 1) (m : ℝ) ((m : ℝ) - 1) := by
            rw [show x ^ 2 - 1 = (c : PadicAlgCl p.val) / (Y : PadicAlgCl p.val) by
              rw [hx, div_sub_one hYne]; congr 1; exact_mod_cast hXY]
            simpa using hJT.div_loss hJY
          have hV2 : VExact p.val (2 : PadicAlgCl p.val) 0 := by
            simpa [hp2] using (VExact.two (p := p.val))
          have hpeel := hJsq.peel_sq_one hV2 (by linarith) (by linarith)
          have mk : ∀ {z : PadicAlgCl p.val}, JExact (z - 1) (m : ℝ) ((m : ℝ) - 1) →
              Shape.square.Local p qPair z ((m : ℝ) * Shape.score qPair 0 1 (((m : ℝ) - 1) / m)) ∧
              Shape.square.Local p qPair (-z)
                ((m : ℝ) * Shape.score qPair (log 2 / 2) 1 (((m : ℝ) - 1) / m)) := by
            intro z hz
            have hzb : JBound (z - Shape.ε true) (m : ℝ) ((m : ℝ) - 1) := by
              simpa [Shape.ε] using hz.bound
            have hnzb : JBound (-z - Shape.ε false) (m : ℝ) ((m : ℝ) - 1) := by
              rw [show -z - Shape.ε false = -(z - 1) by simp [Shape.ε]; ring]; exact hz.neg.bound
            have hd0 : (0 : ℝ) ≤ ((m : ℝ) - 1) / m := div_nonneg (by linarith) hm_pos.le
            have hd1 : ((m : ℝ) - 1) / m ≤ 1 := by rw [div_le_one hm_pos]; linarith
            have htd : (m : ℝ) * (((m : ℝ) - 1) / m) = (m : ℝ) - 1 := mul_div_cancel₀ _ hm_pos.ne'
            constructor
            · refine Shape.Local.scaled true (m : ℝ) (((m : ℝ) - 1) / m)
                (Shape.score qPair 0 1 (((m : ℝ) - 1) / m)) hzb ?_ hm_pos.le hd0 hd1 ?_ ?_ ?_ ?_
              all_goals simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.weightLog,
                Shape.n, hp2, htd]
              linarith
            · refine Shape.Local.scaled false (m : ℝ) (((m : ℝ) - 1) / m)
                (Shape.score qPair (Real.log 2 / 2) 1 (((m : ℝ) - 1) / m)) hnzb ?_ hm_pos.le hd0 hd1 ?_ ?_ ?_ ?_
              all_goals simp [Shape.vd, Shape.wild, Shape.vf, Shape.depth, Shape.weightLog,
                Shape.n, hp2, htd]
              linarith
          have hgp : g p = oddRate qPair m * (m : ℝ) := by
            simp [g, hp2, p.property, hdp, show c ≠ 0 by omega, m]
          rcases hpeel with ⟨hxm, _⟩ | ⟨hxp, _⟩
          · obtain ⟨h1, h2⟩ := mk (by simpa using hxm)
            exact ⟨_, _, 0, 0, LocalPairExt.base h1 rfl, LocalPairExt.base h2 rfl,
              by simp [hp2], by simp [hp2], fun _ => ⟨rfl, rfl⟩,
              by rw [hgp]; unfold oddRate; linarith⟩
          · have hnx : JExact (-x - 1) (m : ℝ) ((m : ℝ) - 1) := by
              rw [show -x - 1 = -(x + 1) by ring]; simpa using hxp.neg
            obtain ⟨h1, h2⟩ := mk hnx
            rw [neg_neg] at h2
            exact ⟨_, _, 0, 0, LocalPairExt.base h2 rfl, LocalPairExt.base h1 rfl,
              by simp [hp2], by simp [hp2], fun _ => ⟨rfl, rfl⟩,
              by rw [hgp]; unfold oddRate; linarith⟩
        · have hV2 : VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 := by
            simpa [hp2] using (VExact.two (p := p.val))
          have mk0 : ∀ {m D : ℝ}, JExact x m (m - D) → 0 ≤ D → (0 : ℝ) ≤ -D + |m| / 2 →
              Shape.square.Local p qPair x 0 ∧ Shape.square.Local p qPair (-x) 0 := by
            intro m D hJ hD hg0
            have hs0 : (0 : ℝ) ≤ min (-Shape.square.vd p.val)
                (Shape.square.vd p.val - Shape.square.wild p.val - D + |m| / (Shape.square.n : ℝ)) := by
              simp [Shape.vd, Shape.wild, Shape.n, hp2]; linarith
            exact ⟨Shape.Local.inactive hJ hD hs0, Shape.Local.inactive hJ.neg hD hs0⟩
          have hpair0 : Shape.square.Local p qPair x 0 ∧ Shape.square.Local p qPair (-x) 0 := by
            by_cases hdx : p.val ∣ X.natAbs
            · have hdy : ¬ p.val ∣ Y.natAbs := fun h => p.property.not_dvd_one (hcop ▸ Nat.dvd_gcd hdx h)
              have hvy : padicValInt p.val Y = 0 := by rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hdy
              have hvx : 4 ≤ padicValInt p.val X := by
                rw [padicValInt, ← Nat.factorization_def _ p.property]; exact fa p.val p.property hdx
              have hJsq : JExact (x ^ 2) (padicValInt p.val X) ((padicValInt p.val X : ℝ) - 1) := by
                rw [hx]; simpa [hvy] using (JExact.intCast (p := p.val) hX).div_loss (JExact.intCast (p := p.val) hY)
              apply mk0 (by simpa using hJsq.of_pow hV2) (by norm_num)
              have : (4 : ℝ) ≤ padicValInt p.val X := by exact_mod_cast hvx
              rw [abs_of_nonneg (by linarith)]; linarith
            · by_cases hdy : p.val ∣ Y.natAbs
              · have hvx : padicValInt p.val X = 0 := by rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hdx
                have hvy : 4 ≤ padicValInt p.val Y := by
                  rw [padicValInt, show Y.natAbs = b by simp [Y], ← Nat.factorization_def _ p.property]
                  exact fb p.val p.property (by simpa [Y] using hdy)
                have hJsq : JExact (x ^ 2) (-(padicValInt p.val Y : ℝ))
                    (-(padicValInt p.val Y : ℝ) - 1) := by
                  rw [hx]; simpa [hvx] using (JExact.intCast (p := p.val) hX).div_loss (JExact.intCast (p := p.val) hY)
                apply mk0 (by simpa using hJsq.of_pow hV2) (by norm_num)
                have : (4 : ℝ) ≤ padicValInt p.val Y := by exact_mod_cast hvy
                rw [abs_of_nonpos (by linarith)]; linarith
              · have hvx : padicValInt p.val X = 0 := by rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hdx
                have hvy : padicValInt p.val Y = 0 := by rw [padicValInt]; exact padicValNat.eq_zero_of_not_dvd hdy
                have hJX : JExact (X : PadicAlgCl p.val) 0 (0 - 0) :=
                  ⟨by simpa [hvx] using VExact.intCast (p := p.val) hX,
                   by simpa using (JBound.intCast (p := p.val) X).der⟩
                have hJY : JExact (Y : PadicAlgCl p.val) 0 (0 - 0) :=
                  ⟨by simpa [hvy] using VExact.intCast (p := p.val) hY,
                   by simpa using (JBound.intCast (p := p.val) Y).der⟩
                exact mk0 (by simpa using (show JExact (x ^ 2) 0 (0 - 0) by
                  rw [hx]; simpa using hJX.div_loss hJY).of_pow hV2) le_rfl (by simp)
          exact ⟨0, 0, 0, 0, LocalPairExt.base hpair0.1 rfl, LocalPairExt.base hpair0.2 rfl,
            by simp [hp2], by simp [hp2], fun _ => ⟨rfl, rfl⟩, by simp [g, hp2, hdp]⟩)
    hbig
  rwa [hg_sum.eq] at hglob

/-- Positive-weight pair-overlap `Shape.square` master inequality for `a + b = c` at `qPair = 11 / 4`. -/
theorem posPair_sum_master {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Targets.Full 4 a) (fb : Targets.Full 4 b) (fc : Targets.Full 4 c) (hc42 : 2 ^ 42 ≤ c) :
    (∑ p ∈ c.primeFactors.erase 2,
        oddRate qPair (c.factorization p) * (c.factorization p : ℝ) * log (p : ℝ))
      + (if c.factorization 2 = 4 then twoGainV4Ext
          else twoGain qPair (c.factorization 2) +
            if c.factorization 2 = 0 then (3 : ℝ) / 7 else 0) * log 2
      ≤ log (sqrt (a : ℝ) + sqrt (b : ℝ)) + log 2 + 0.63959 := by
  have hcore := posPair_sum_master_core (Lmax := 4) ha hb he hab fa fb fc hc42
    (fun w R hw hs hr hcard K _ _ _ f w' hfw => by
      have hw' : Shape.square.Root w' := f.injective (by simpa [Shape.Root, hfw] using hw)
      obtain ⟨L, hL, hfr⟩ := cyclic_framed .square f R w' hw' (hfw.symm ▸ hs) hr
      have hcard_r : (R.card : ℝ) ≤ 4 := by exact_mod_cast hcard
      exact ⟨L, by simp only [Shape.n, Nat.cast_ofNat] at hL; linarith,
        fun z hz => hfr z hz⟩)
  have hmax : max ((qPair - 2) / (qPair - 1) * log 2) (log 4 + budget qPair) ≤ 0.63959 :=
    max_le (bonus_le_budget_qPair.trans budget_qPair_le) budget_qPair_le
  linarith

/-! ### Headline unconditional and conditional window reductions -/

private lemma arch_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (he : a + b = c) :
    log (sqrt (a : ℝ) + sqrt (b : ℝ)) ≤ log (c : ℝ) / 2 + log 2 / 2 := by
  have hsq : sqrt (a : ℝ) + sqrt (b : ℝ) ≤ sqrt (2 * (c : ℝ)) := by
    rw [le_sqrt (by positivity) (by positivity)]
    have hc_eq : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast he
    nlinarith [sq_sqrt (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
      sq_sqrt (Nat.cast_nonneg b : (0 : ℝ) ≤ b),
      sq_nonneg (sqrt (a : ℝ) - sqrt (b : ℝ))]
  calc log (sqrt (a : ℝ) + sqrt (b : ℝ))
      ≤ log (sqrt (2 * (c : ℝ))) := log_le_log (by positivity) hsq
    _ = log (c : ℝ) / 2 + log 2 / 2 := by
        rw [log_sqrt (by positivity), log_mul (by norm_num) (by exact_mod_cast (show c ≠ 0 by omega))]
        ring

private lemma odd_sum_qPair_ge {c : ℕ} (hc : 0 < c) (fc : Targets.Full 4 c) :
    (0.54619 : ℝ) * (log (c : ℝ) - (c.factorization 2 : ℝ) * log 2) ≤
      ∑ p ∈ c.primeFactors.erase 2,
        oddRate qPair (c.factorization p) * (c.factorization p : ℝ) * log (p : ℝ) := by
  rw [← sum_odd_primeFactors_log hc, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hdvd := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hnn : 0 ≤ (c.factorization p : ℝ) * log (p : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hpr.one_le))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (oddRate_qPair_4_ge.trans (oddRate_mono one_lt_qPair (by decide) (fc p hpr hdvd))) hnn

private lemma lt_two_pow_of_log {c k : ℕ} (hc : 0 < c)
    (h : log (c : ℝ) < (k : ℝ) * log 2) : c < 2 ^ k := by
  have hlog : log (c : ℝ) < log ((2 ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]; exact h
  exact_mod_cast (log_lt_log_iff (by exact_mod_cast hc) (by positivity)).mp hlog

/-- **Unconditional `v_2(c) = 4` cutoff:** every coprime `Full 4` sum `a + b = c` with
`c.factorization 2 = 4` satisfies `c < 2 ^ 58` (down from `2 ^ 60` in `r29` and `2 ^ 62` in `r27`). -/
theorem even_c_v4_lt_pow58 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Targets.Full 4 a) (fb : Targets.Full 4 b) (fc : Targets.Full 4 c)
    (hv4 : c.factorization 2 = 4) :
    c < 2 ^ 58 := by
  have hc42 := (four_full_c_in_window74 ha hb he hab fa fb fc).1
  have hm := posPair_sum_master ha hb he hab fa fb fc hc42
  have hoddS := odd_sum_qPair_ge (show 0 < c by omega) fc
  have harch := arch_le ha hb he
  rw [hv4] at hm hoddS
  simp only [Nat.cast_ofNat, ↓reduceIte, twoGainV4Ext] at hm hoddS
  apply lt_two_pow_of_log (by omega)
  push_cast
  linarith [log_two_gt_d9]

/-- **2-bit unconditional drop for even `c` (16 bits total from `2 ^ 74`):** every coprime
`Full 4` sum `a + b = c` with `2 ∣ c` satisfies `c < 2 ^ 58`. -/
theorem even_c_lt_pow58 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Targets.Full 4 a) (fb : Targets.Full 4 b) (fc : Targets.Full 4 c) (h2 : 2 ∣ c) :
    c < 2 ^ 58 := by
  have hm4 : 4 ≤ c.factorization 2 := fc 2 Nat.prime_two h2
  by_cases hv4 : c.factorization 2 = 4
  · exact even_c_v4_lt_pow58 ha hb he hab fa fb fc hv4
  · have hstrat := even_c_stratified_lt ha hb he hab fa fb fc h2
    have hpow : evenCMaxPow (c.factorization 2) ≤ 58 := by
      generalize c.factorization 2 = m at hm4 hv4
      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | omega | decide | (simp [evenCMaxPow]; try omega)
    exact hstrat.trans_le (Nat.pow_le_pow_right (by decide) hpow)

/-- **Unconditional root-target reduction** plugging in `c < 2 ^ 50`, leaving only
`[2^50, 2^65)` odd and the three even bands `v_2(c) = 4 (< 2^58)`, `5 (< 2^57)`, `6 (< 2^53)`. -/
theorem all_four_targets_of_window50_even58
    (h50 : ∀ a b c : ℕ, Targets.Full 4 a → Targets.Full 4 b → Targets.Full 4 c →
      a.Coprime b → c < 2 ^ 50 → a + b ≠ c)
    (hodd : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
      Targets.Full 4 a → Targets.Full 4 b → Targets.Full 4 c →
      ¬ 2 ∣ c → 2 ^ 50 ≤ c → c < 2 ^ 65 → False)
    (he4 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b →
      Targets.Full 4 a → Targets.Full 4 b → Targets.Full 4 c →
      c.factorization 2 = 4 → 2 ^ 50 ≤ c → c < 2 ^ 58 → False)
    (he5 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b →
      Targets.Full 4 a → Targets.Full 4 b → Targets.Full 4 c →
      c.factorization 2 = 5 → 2 ^ 50 ≤ c → c < 2 ^ 57 → False)
    (he6 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b →
      Targets.Full 4 a → Targets.Full 4 b → Targets.Full 4 c →
      c.factorization 2 = 6 → 2 ^ 50 ≤ c → c < 2 ^ 53 → False) :
    Target_JSP000780_FourFull ∧ Target_JSP000780_HigherPowerful ∧
    Erdos939.Erdos939Sums 4 = ∅ ∧ ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty) := by
  refine all_four_targets_of_window50_and_narrow h50 hodd ?_ he5 he6
  intro a b c ha hlt he hab fa fb fc hv4 hlo _
  exact he4 a b c ha hlt he hab fa fb fc hv4 hlo (even_c_v4_lt_pow58 ha (by omega) he hab fa fb fc hv4)

/-- **Conditional `L = 2` framing bound for odd `c`:** if `HasSquareFrameTwo` holds, every
coprime `Full 4` sum `a + b = c` with `¬ 2 ∣ c` satisfies `c < 2 ^ 55` (`54.12 < 55` at `qPair = 11 / 4`,
limited by the small-`W` branch `max ((3/7) * log 2) (log 2 + budget qPair) = (3/7) * log 2`). -/
theorem odd_c_lt_pow55_of_frame_two (hF2 : HasSquareFrameTwo) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Targets.Full 4 a) (fb : Targets.Full 4 b) (fc : Targets.Full 4 c) (hodd : ¬ 2 ∣ c) :
    c < 2 ^ 55 := by
  have hc42 := (four_full_c_in_window74 ha hb he hab fa fb fc).1
  have hm := posPair_sum_master_core (Lmax := 2) ha hb he hab fa fb fc hc42 hF2
  have hoddS := odd_sum_qPair_ge (show 0 < c by omega) fc
  have harch := arch_le ha hb he
  have hmax : max ((qPair - 2) / (qPair - 1) * log 2) (log 2 + budget qPair) =
      (3 : ℝ) / 7 * log 2 := by
    rw [max_eq_left log2_budget_le_bonus_qPair, show (qPair - 2) / (qPair - 1) = (3 : ℝ) / 7 by
      norm_num [qPair]]
  have hv0 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hodd
  rw [hv0, hmax] at hm
  rw [hv0] at hoddS
  simp only [Nat.cast_zero, zero_mul, sub_zero, ↓reduceIte, twoGain,
    show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≤ 3 by decide] at hm hoddS
  apply lt_two_pow_of_log (by omega)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  push_cast
  linarith

/-- **Conditional root-target reduction under `HasSquareFrameTwo`** given `¬ 2 ∣ c` and `c < 2 ^ 55`. -/
theorem all_four_targets_of_frame_two_and_odd55 (hF2 : HasSquareFrameTwo)
    (heven : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b →
      Targets.Full 4 a → Targets.Full 4 b → Targets.Full 4 c → 2 ∣ c → False)
    (hodd55 : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
      Targets.Full 4 a → Targets.Full 4 b → Targets.Full 4 c → ¬ 2 ∣ c → c < 2 ^ 55 → False) :
    Target_JSP000780_FourFull ∧ Target_JSP000780_HigherPowerful ∧
    Erdos939.Erdos939Sums 4 = ∅ ∧ ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty) := by
  refine all_four_targets_of_window65_even60 ?_ ?_
  · intro a b c ha hb he hab fa fb fc hnc _ _
    exact hodd55 a b c ha hb he hab fa fb fc hnc
      (odd_c_lt_pow55_of_frame_two hF2 ha hb he hab fa fb fc hnc)
  · intro a b c ha hlt he hab fa fb fc hm4 _ _ _
    exact heven a b c ha hlt he hab fa fb fc (Nat.dvd_of_factorization_pos (by omega))

end JSP000780.PosPairOverlap
