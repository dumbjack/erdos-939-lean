module
public import Erdos939.PairOverlapJet

@[expose] public section

/-!
# Positive-Weight Pair-Overlap Local Jet Estimate (`r30_parallel_push`)

Extends `JSP000780.PairOverlap.pairBonus` (which applies only when `f.w = 0`) to a clean
positive-weight regime (`PosPairCond I p f`) by coupling `(m = 0)` and `(m = 1)` over the
overlapping sub-band `D = [I.lo, I.hi / p)` using an `h₁₁`-only Frobenius shift transfer
(no `β` extraction or `δ_act` case split).

## Mechanism
When `p * I.lo < I.hi ≤ p ^ 2 * I.lo`, `0 < w`, `0 ≤ d ≤ c`, and the four breakpoint-free
inequalities hold:
- `d / (p * I.lo) ≤ w`,
- `w ≤ c / I.hi`,
- `(c / p - threshold p 1) / I.lo ≤ w`,
- `w ≤ (2 * c - d) / I.hi`,

we bound the `m = 0` request defect directly via upstream `Jets.eventually_priced`, then on
`m = 1` transfer the line `y₁ = α + teich 0 x * β` via `block_one_step` from `m = 0` to `m = 1`
at height `f₁(r) = A - w / 2 + (c / p) / r` above the covered floor `fA(r) = A + w / 2`.
Setting
- `h₁₁(r) = A - w / 2 + ((Z + c) / p) / r`,
- `h₂₁(r) = A - w / 2 + ((Z + d) / p) / r`,

yields the exact nonnegative additive bonus
`posPairBonus I p f = (c / p) * D.width - w * D.len ≥ 0`.
At `p = 2`, `I = [4/11, 1]` (`q = 11/4`), and the `v_2(c) = 4` long slot
`c = 2 * log 2`, `d = log 2`, `σ = log 2 / 2`, choosing `w = 3/2 * log 2` yields
`posPairBonus = (3/4 - 3/2 * log (11/8)) * log 2` and lifts the `v_2(c) = 4` long gain from
`0.4746` to `0.6638`, dropping the unconditional `v_2(c) = 4` cutoff below `2 ^ 58`.
-/

noncomputable section
set_option autoImplicit false

namespace JSP000780.PosPairOverlap

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Profile MeasureTheory Spectral
open ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith
open JSP000780.PairOverlap
open scoped Classical BigOperators

/-! ### Positive-weight pair-overlap condition and bonus -/

/-- Breakpoint-free positive-weight condition for coupling `(m = 0, m = 1)` over `[I.lo, I.hi / p)`. -/
def PosPairCond (I : Band) (p : Nat.Primes) (f : Flag) : Prop :=
  (p.val : ℝ) * I.lo < I.hi ∧
  I.hi ≤ (p.val : ℝ) ^ 2 * I.lo ∧
  0 < f.w ∧
  0 ≤ f.d ∧
  f.d ≤ f.c ∧
  f.d / ((p.val : ℝ) * I.lo) ≤ f.w ∧
  f.w ≤ f.c / I.hi ∧
  (f.c / (p.val : ℝ) - threshold p 1) / I.lo ≤ f.w ∧
  f.w ≤ (2 * f.c - f.d) / I.hi

/-- Closed-form positive-weight `(m = 0, m = 1)` pair-overlap bonus on `I` at prime `p`. -/
def posPairBonus (I : Band) (p : Nat.Primes) (f : Flag) : ℝ :=
  if h : PosPairCond I p f then
    (f.c / (p.val : ℝ)) * (pairBand p I h.1).width - f.w * (pairBand p I h.1).len
  else 0

theorem posPairBonus_nonneg (I : Band) (p : Nat.Primes) (f : Flag) :
    0 ≤ posPairBonus I p f := by
  unfold posPairBonus
  split_ifs with h
  · rcases h with ⟨hlo, _, _, _, _, _, hwc, _, _⟩
    set D := pairBand p I hlo
    have hp0 : (0 : ℝ) < p.val := zero_lt_one.trans (prime_gt p)
    have hhi0 : 0 < I.hi := I.hi_pos
    have hle : ∫ _r in (D : Set ℝ), f.w ∂logHaar ≤
        ∫ r in (D : Set ℝ), (f.c / (p.val : ℝ)) * r⁻¹ ∂logHaar := by
      refine setIntegral_mono_on (integrableOn_const D.logHaar_lt_top.ne)
        (D.integrable_inv.const_mul _) D.measurableSet fun r hr => ?_
      have hr0 := D.mem_pos hr
      have hr_hi : r ≤ I.hi / (p.val : ℝ) := hr.2.le
      have hinv : (p.val : ℝ) / I.hi ≤ r⁻¹ := by
        rw [div_le_iff₀ hhi0, ← div_eq_inv_mul, le_div_iff₀ hr0]
        have := (le_div_iff₀ hp0).mp hr_hi
        linarith
      calc f.w ≤ f.c / I.hi := hwc
        _ = (f.c / (p.val : ℝ)) * ((p.val : ℝ) / I.hi) := by field_simp
        _ ≤ (f.c / (p.val : ℝ)) * r⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (div_nonneg f.c_nonneg hp0.le)
    rw [setIntegral_const, D.logHaar_real, smul_eq_mul, mul_comm D.len,
      integral_const_mul, D.integral_inv] at hle
    linarith
  · exact le_rfl

theorem posPairBonus_null (I : Band) (p : Nat.Primes) {f : Flag} (hf : f.Null) :
    posPairBonus I p f = 0 := by
  unfold posPairBonus
  split_ifs with h
  · exact (h.2.2.1.ne' hf.1).elim
  · rfl

/-- Combined zero-weight + positive-weight pair-overlap bonus. -/
def pairBonusExt (I : Band) (p : Nat.Primes) (f : Flag) : ℝ :=
  pairBonus I p f + posPairBonus I p f

theorem pairBonusExt_nonneg (I : Band) (p : Nat.Primes) (f : Flag) :
    0 ≤ pairBonusExt I p f :=
  add_nonneg (pairBonus_nonneg I p f) (posPairBonus_nonneg I p f)

theorem pairBonusExt_null (I : Band) (p : Nat.Primes) {f : Flag} (hf : f.Null) :
    pairBonusExt I p f = 0 := by
  simp [pairBonusExt, pairBonus_null I p hf, posPairBonus_null I p hf]

theorem pairBonusExt_of_pos {I : Band} {p : Nat.Primes} {f : Flag} (h : PosPairCond I p f) :
    pairBonusExt I p f =
      (f.c / (p.val : ℝ)) * (pairBand p I h.1).width - f.w * (pairBand p I h.1).len := by
  have hw0 : f.w ≠ 0 := h.2.2.1.ne'
  simp [pairBonusExt, pairBonus, pairBonusCoeff, hw0, posPairBonus, h]

theorem pairBonusExt_of_not_pos {I : Band} {p : Nat.Primes} {f : Flag} (h : ¬ PosPairCond I p f) :
    pairBonusExt I p f = pairBonus I p f := by
  simp [pairBonusExt, posPairBonus, h]

/-! ### Local `pairFold` and `BProbe` helpers -/

private theorem pairFold_exists' (p : Nat.Primes) (I : Band)
    (hlo : (p.val : ℝ) * I.lo < I.hi) (hhi : I.hi ≤ (p.val : ℝ) ^ 2 * I.lo) :
    ∃ F : Fold p I, pairBand p I hlo ∈ F.parts ∧
      F.shifts (pairBand p I hlo) = {0, 1} ∧
      ∀ D ∈ F.parts, D ≠ pairBand p I hlo → F.shifts D = {0} := by
  set Dp := pairBand p I hlo
  have hp : (1 : ℝ) < p.val := prime_gt p
  have hp0 : (0 : ℝ) < p.val := zero_lt_one.trans hp
  have hDp_hi : I.hi / p.val ≤ p.val * I.lo := by rw [div_le_iff₀' hp0]; nlinarith
  have hDp_sub : Dp ≤ Jets.base p I := Band.le_iff.mpr ⟨le_rfl, hDp_hi⟩
  have hDp_iff : ∀ r ∈ Dp, ∀ m, factor p m * r ∈ I ↔ m ∈ ({0, 1} : Finset ℕ) := by
    intro r hr m
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hr_lo : I.lo ≤ r := hr.1
    have hr_hi : r < I.hi / p.val := hr.2
    match m with
    | 0 =>
      simp only [factor, pow_zero, one_mul, true_or, iff_true, Band.mem_iff]
      exact ⟨hr_lo, hr_hi.trans ((div_lt_iff₀' hp0).mpr (lt_mul_of_one_lt_left I.hi_pos hp))⟩
    | 1 =>
      simp only [factor, pow_one, or_true, iff_true, Band.mem_iff]
      exact ⟨by nlinarith, (lt_div_iff₀' hp0).mp hr_hi⟩
    | m + 2 =>
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        Nat.reduceEqDiff, or_false, iff_false]
      intro hm
      have hge : (p.val : ℝ) ^ 2 ≤ factor p (m + 2) := pow_le_pow_right₀ hp.le (by omega)
      exact hm.2.not_ge (hhi.trans (mul_le_mul hge hr_lo I.pos.le ((sq_nonneg _).trans hge)))
  rcases hDp_hi.eq_or_lt with heq | hlt
  · refine ⟨⟨{Dp}, by simp [hDp_sub], fun r hr => ⟨Dp, by simp, hr.1, hr.2.trans_eq heq.symm⟩,
      by simp, fun _ => {0, 1}, fun D hD r hr m => ?_⟩, by simp, rfl, by simp⟩
    obtain rfl := Finset.mem_singleton.mp hD
    exact hDp_iff r hr m
  · let Ds : Band := ⟨I.hi / p.val, p.val * I.lo, div_pos I.hi_pos hp0, hlt⟩
    have hDs_sub : Ds ≤ Jets.base p I := Band.le_iff.mpr ⟨Dp.lt.le, le_rfl⟩
    have hdisj : Disjoint (Dp : Set ℝ) (Ds : Set ℝ) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1.2.not_ge h2.1
    have hne : Dp ≠ Ds := fun h => Dp.lt.ne (congrArg Band.lo h)
    refine ⟨⟨{Dp, Ds}, by simp [hDp_sub, hDs_sub], fun r hr => ?_,
      by simp [Set.pairwiseDisjoint_insert, hdisj],
      fun D => if D = Dp then {0, 1} else {0}, fun D hD r hr m => ?_⟩,
      by simp, by simp, fun D _ hDn => by simp [hDn]⟩
    · rcases lt_or_ge r (I.hi / p.val) with h1 | h1
      · exact ⟨Dp, by simp, hr.1, h1⟩
      · exact ⟨Ds, by simp, h1, hr.2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl
      · simpa using hDp_iff r hr m
      · simp only [hne.symm, ↓reduceIte, Finset.mem_singleton]
        match m with
        | 0 =>
          simp only [factor, pow_zero, one_mul, iff_true, Band.mem_iff]
          exact ⟨Dp.lt.le.trans hr.1, hr.2.trans hlo⟩
        | m + 1 =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false]
          intro hm
          have hge : (p.val : ℝ) ≤ factor p (m + 1) := le_self_pow₀ hp.le (by omega)
          have hmul : I.hi ≤ (p.val : ℝ) * r := (div_le_iff₀' hp0).mp hr.1
          exact hm.2.not_ge (hmul.trans (mul_le_mul_of_nonneg_right hge
            ((div_pos I.hi_pos hp0).trans_le hr.1).le))

private lemma emb_surj' {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinPlace K) :
    Function.Surjective (emb v) := by
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun σ τ h => ?_, ?_⟩).2
  · apply inv_injective; ext x; apply v.embedding.injective
    exact (algebraMap _ ℂ_[v.resPrime]).injective (DFunLike.congr_fun h x)
  · rw [NumberField.Embeddings.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

private theorem requests_ge_block' {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {v : FinPlace K} {P : Prism v.resPrime K} {s : Spectral.Input K}
    {b : Budget v.resPrime} (T : Frame L P b) {I : Sector}
    {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (α β : ∀ i, Y i →+ T.X i) {D : Band} {m : ℕ} {U B₀ : ℝ}
    (hm : m ≤ b.shifts) (c : Clearing s v P m)
    {k : Strip b} (hk : k ≤ Strip.rect b D U)
    (hcont : T.block I m 2 (k.tilt B₀) ≤ T.envelope c I k) :
    (T.block I m 2 (k.tilt B₀)).pull (T.common α β c) ≤ T.requests α β I s D m U := by
  refine (pull_mono _ hcont).trans ?_
  unfold Frame.envelope Frame.joint
  rw [Coeff.star_finset_sup, pull_finset_sup]
  refine Finset.sup_le fun σ _ => ?_
  obtain ⟨τ, rfl⟩ := emb_surj' v σ
  rw [Frame.common, Coeff.row_star]
  have hmod := T.C.row_mod α β (T.jet I (branch v m τ) 2 k)
    (T.kill_jet I (s := branch v m τ) hm le_rfl k)
    (by simpa [neg_sub] using (c.alpha τ).neg_right)
    (by simpa [neg_sub] using (c.beta τ).neg_right)
  refine hmod.trans ?_
  rw [← Coeff.row_star]
  exact (pull_mono _ ((T.C.star_le (T.stable_jet I _ _ _) _).trans (T.jet_mono I _ _ hk))).trans
    (Finset.le_sup_of_le (Finset.mem_univ τ) le_rfl)

private def prismDerivation' {K : Type} [Field K] [NumberField K]
    {p : Nat.Primes} (P : Prism p K) : Jet p.val where
  D x := P.D x
  add x y := by
    rw [show ((x + y : PadicAlgCl p) : ℂ_[p]) = _ from map_add (algebraMap _ ℂ_[p]) x y]
    simpa using! P.D_add x y
  mul x y := by
    rw [show ((x * y : PadicAlgCl p) : ℂ_[p]) = _ from map_mul (algebraMap _ ℂ_[p]) x y]
    simpa using! P.D_mul x y

private theorem clearing_row' {K : Type} [Field K] [NumberField K]
    (s : Spectral.Input K) (v : FinPlace K) (P : Prism v.resPrime K) :
    ∃ r x : ℂ_[v.resPrime], r ≠ 0 ∧ ‖r‖ ≤ 1 ∧ -Real.log ‖r‖ = s.δ v ∧
      ‖x‖ ≤ Real.exp (-(s.flag v).c) ∧ ‖P.D x‖ ≤ Real.exp (-(s.flag v).d) ∧
      (∀ τ, emb v τ (hot s v τ) = r) ∧
      ∀ τ, emb v τ (cold s v τ) = r * x := by
  let y : Fin 2 → K := fun i => s.x i
  let f := s.flag v
  let e := emb v 1
  have norm_e (z : K) : ‖e z‖ = v.abv z := by simp [e, emb_apply]
  have ne : f.pivot y ≠ 0 := (s.fits v).1
  have k (τ) (i) : emb v τ (s.L (s.slot τ) i) = e (y i) := by
    rw [s.slot_eq]; simp [emb_apply, e, y]
  refine ⟨e (f.pivot y), e (f.slope y), (map_ne_zero e).mpr ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_e]; exact (f.abv_pivot_le ..).trans (max_le (v.abv_le_one _) (v.abv_le_one _))
  · rw [norm_e]; exact (s.fits v).delta_eq.symm
  · rw [norm_e]; exact (s.fits v).abv_slope
  · exact (s.fits v).der_slope (prismDerivation' P)
  · intro τ; simp [hot, Flag.pivot, k, f]
  · intro τ; rw [← map_mul, Flag.slope, mul_div_cancel₀ _ ne]; simp [cold, Flag.cross, k, f]

private theorem atLeast_of_norm' {K : Type} [Field K] [NumberField K]
    {p : Nat.Primes} (P : Prism p K) {t : P.R} (ht : P.isTeich t)
    (m : ℕ) (σ : K →+* ℂ_[p]) {c : ℝ} (h : ‖P.ev (m, σ) t‖ ≤ Real.exp (-c)) :
    P.AtLeast t (c / factor p m) := by
  refine ⟨ht, fun hn i => ?_⟩
  rw [P.teich_w ht i (m, σ)]
  have he := Real.log_le_log (norm_pos_iff.mpr (P.teich_ne ht hn _)) h
  rw [Real.log_exp, ← neg_le_neg_iff, neg_neg] at he
  exact div_le_div_of_nonneg_right he (factor_pos ..).le

private def mkClearing' {K : Type} [Field K] [NumberField K]
    (s : Spectral.Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    {r x y : ℂ_[v.resPrime]} (hr : ‖r‖ ≤ 1) (nr : r ≠ 0) (wr : -Real.log ‖r‖ = s.δ v)
    (hx : ‖x‖ ≤ Real.exp (-(s.flag v).c)) (hdx : ‖P.D x‖ ≤ Real.exp (-(s.flag v).d))
    (er : ∀ τ, emb v τ (hot s v τ) = r) (ex : ∀ τ, emb v τ (cold s v τ) = r * x)
    (hp : 0 < ‖y‖) (hy' : ‖y‖ ≤ 1) (hys : ‖y‖ ≤ Real.exp (s.flag v).d)
    (hry : ‖y * P.D r‖ ≤ 1) (m : ℕ) : Clearing s v P m := by
  let Z := -Real.log ‖y‖
  have hx' : ‖x‖ ≤ 1 := hx.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (s.flag v).c_nonneg))
  have ey : ‖y‖ = Real.exp (-Z) := by rw [show -Z = Real.log ‖y‖ from neg_neg _, Real.exp_log hp]
  have shift : 0 ≤ Z + (s.flag v).d := by rw [ey, Real.exp_le_exp] at hys; linarith
  have sm {a : ℂ_[v.resPrime]} {c : ℝ} (ha : ‖a‖ ≤ Real.exp (-c)) :
      ‖y * a‖ ≤ Real.exp (-(Z + c)) := by
    rw [norm_mul, neg_add, Real.exp_add, ← ey]; exact mul_le_mul_of_nonneg_left ha hp.le
  have hxy : ‖y * P.D x‖ ≤ 1 :=
    (sm hdx).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr shift))
  let z := P.teich m y
  have ez (σ) : P.ev (m, σ) z = y := P.ev_teich _ _ _ hy'
  let a := z * P.teich m r + P.xi m * P.teich m (y * P.D r)
  have ea (σ) : P.ev (m, σ) a = y * r := by
    have e : P.ev (m, σ) (P.xi m) = 0 := (P.ker ..).mpr (P.eta_dvd_xi _)
    unfold a; rw [map_add, map_mul, map_mul, ez, P.ev_teich _ _ _ hr, e, zero_mul, add_zero]
  have dv (τ) : P.eta (branch v m τ) ^ 2 ∣ z * P.of (hot s v τ) - a := by
    have he : emb v τ (hot s v τ) = emb v τ (1 : 𝓞 K) * r := by simp [er]
    have := P.clear (branch v m τ) 1 _ r y hr hy' hry he
    rwa [map_one, one_mul] at this
  let t₀ := z * P.teich m x
  let t₁ := P.teich m (y * P.D x)
  let σ := emb v 1
  have ny : y ≠ 0 := norm_pos_iff.mp hp
  have tz := P.isTeich_teich m y
  refine ⟨Z, neg_nonneg.mpr (Real.log_nonpos hp.le hy'), shift, a,
    fun ρ => by rw [ea]; exact mul_ne_zero ny nr, ?_, z, tz, ?_, ?_, t₀, t₁, ?_, ?_, ?_, ?_⟩
  · intro ρ; rw [Prism.w, ea, norm_mul, Real.log_mul hp.ne' (norm_ne_zero_iff.mpr nr), neg_add, wr]; rfl
  · intro h0; exact ny (by rw [← ez σ, h0, map_zero])
  · intro i; rw [P.teich_w tz i (m, σ), Prism.w, ez]; rfl
  · refine atLeast_of_norm' P (P.teich_mul tz (P.isTeich_teich ..)) m σ ?_
    rw [map_mul, ez, P.ev_teich _ _ _ hx']; exact sm hx
  · refine atLeast_of_norm' P (P.isTeich_teich ..) m σ ?_
    rw [P.ev_teich _ _ _ hxy]; exact sm hdx
  · intro τ; rw [sq z, mul_assoc, mul_comm a, ← mul_sub]; exact dvd_mul_of_dvd_right (dv τ) _
  · intro τ
    let t := t₀ + P.xi m * t₁
    have h : P.eta (branch v m τ) ^ 2 ∣ z * P.of (cold s v τ) - P.of (hot s v τ) * t :=
      P.clear _ _ _ x y hx' hy' hxy ((ex τ).trans (by rw [← er τ]; rfl))
    have := dvd_add (dvd_mul_of_dvd_right h z) (dvd_mul_of_dvd_left (dv τ) t)
    rw [mul_sub, sub_mul, mul_assoc z (P.of (hot s v τ)), sub_add_sub_cancel, ← mul_assoc, ← sq] at this
    exact this

private lemma area_const_add_inv' {p : Nat.Primes} {b : Budget p} {D : Band} {g : Strip b}
    (hg : g.On D) {a c : ℝ} (hval : ∀ r ∈ D, g r = a + c / r) :
    g.area = a * D.len + c * D.width := by
  rw [hg.area_eq, setIntegral_congr_fun D.measurableSet hval]
  simp_rw [div_eq_mul_inv]
  have ha_int : IntegrableOn (fun _ : ℝ => a) (D : Set ℝ) logHaar :=
    integrableOn_const D.logHaar_lt_top.ne
  rw [integral_add ha_int (D.integrable_inv.const_mul c),
    setIntegral_const, D.logHaar_real, smul_eq_mul, mul_comm D.len,
    integral_const_mul, D.integral_inv]

private lemma exists_affine_strip' {p : Nat.Primes} {b : Budget p} {D : Band}
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (he : D.hi * a + c ≤ b.energy) :
    ∃ g : Strip b, g.On D ∧ ∀ r ∈ D, g r = a + c / r := by
  refine Strip.exists_band (fun r => a + c / r) (by fun_prop)
    (fun r hr => add_nonneg ha (div_nonneg hc (D.mem_pos hr).le)) (fun r hr => ?_)
  rw [mul_add, mul_div_cancel₀ _ (D.mem_pos hr).ne']
  exact (add_le_add (mul_le_mul_of_nonneg_right hr.2.le ha) le_rfl).trans he

private lemma defect_sup_pair' {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {I : Sector} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (P₀ P₁ G : BProbe L I Y) :
    (P₀ ⊔ P₁).defect G ≤ P₀.defect G + P₁.defect (P₀ ⊔ G) := by
  have h1 : (P₀ ⊔ P₁) ⊔ G = P₁ ⊔ (P₀ ⊔ G) := by ac_rfl
  simp only [defect, h1]; linarith

private lemma row_split_three' {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] {X Y : ι → Type}
    [∀ i, CommRing (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (C : Coeff u R X) {I : Sector} (α β : ∀ i, Y i →+ X i) (Q : BProbe L I X)
    (a b c d : R) :
    Q.pull (C.row α β a (b + c + d)) ≤
      Q.pull (C.row α β a b) ⊔ Q.pull (C.row α β 0 c) ⊔ Q.pull (C.row α β 0 d) := by
  calc Q.pull (C.row α β a (b + c + d))
      = Q.pull (C.row α β (a + 0) (b + c + d)) := by rw [add_zero]
    _ ≤ Q.pull (C.row α β a (b + c)) ⊔ Q.pull (C.row α β 0 d) := C.row_add α β Q a (b + c) 0 d
    _ ≤ (Q.pull (C.row α β a b) ⊔ Q.pull (C.row α β 0 c)) ⊔ Q.pull (C.row α β 0 d) :=
        sup_le_sup_right (by simpa only [add_zero] using C.row_add α β Q a b 0 c) _

private lemma row_zero_left' {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] {X Y : ι → Type}
    [∀ i, CommRing (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (C : Coeff u R X) {I : Sector} (α β : ∀ i, Y i →+ X i) (Q : BProbe L I X) (y : R) :
    Q.pull (C.row α β 0 y) ≤ (C.star y Q).pull β := by
  refine (C.row_le α β Q 0 y).trans ?_
  rw [Coeff.star_zero, pull_bot, bot_sup_eq]

private lemma psi_tile1_eq_d {I : Band} {p : Nat.Primes} {f : Flag} (h : PosPairCond I p f) :
    f.psi (tile p (pairBand p I h.1) 1) = (f.d / (p.val : ℝ)) * (pairBand p I h.1).width := by
  rcases h with ⟨hlo, _, _, _, _, hdw, _, _, hw2⟩
  set D := pairBand p I hlo
  have hp0 : (0 : ℝ) < p.val := zero_lt_one.trans (prime_gt p)
  change (∫ u in (tile p D 1 : Set ℝ), Jets.density f u ∂logHaar) = _
  have heq : (∫ u in (tile p D 1 : Set ℝ), Jets.density f u ∂logHaar) =
      ∫ u in (tile p D 1 : Set ℝ), f.d * u⁻¹ ∂logHaar := by
    refine setIntegral_congr_fun (tile p D 1).measurableSet fun u hu => ?_
    have hu_lo : (p.val : ℝ) * I.lo ≤ u := by
      simpa [tile, D, pairBand, factor, pow_one, Band.mem_iff, Band.scale] using hu.1
    have hu_hi : u ≤ I.hi := by
      have h1 : u < (p.val : ℝ) * (I.hi / (p.val : ℝ)) := by
        simpa [tile, D, pairBand, factor, pow_one, Band.mem_iff, Band.scale] using hu.2
      rw [mul_div_cancel₀ _ hp0.ne'] at h1
      exact h1.le
    have hu0 : 0 < u := (mul_pos hp0 I.pos).trans_le hu_lo
    have h1 : f.d / u ≤ f.w := by
      refine (div_le_div_of_nonneg_left ‹_› (mul_pos hp0 I.pos) hu_lo).trans hdw
    have h2 : f.d / u ≤ 2 * f.c / u - f.w := by
      have hnn : 0 ≤ 2 * f.c - f.d := by linarith
      have : f.w ≤ (2 * f.c - f.d) / u :=
        hw2.trans (div_le_div_of_nonneg_left hnn hu0 hu_hi)
      rw [sub_div] at this; linarith
    change min f.w (min (2 * f.c / u - f.w) (f.d / u)) = f.d * u⁻¹
    rw [min_eq_right h2, min_eq_right h1, div_eq_mul_inv]
  rw [heq, integral_const_mul, (tile p D 1).integral_inv]
  simp [tile, factor, pow_one, Band.width_scale]
  ring

private lemma tilt_F_of_atLeast {K : Type} [Field K] [NumberField K]
    {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {v : FinPlace K} {b : Budget v.resPrime} {P : Prism v.resPrime K}
    (T : Frame L P b) (I : Sector) (g : Strip b) {x : P.R} {t : ℝ}
    (ht : 0 ≤ t) (hx : P.AtLeast x t) :
    T.C.star x (T.F I g) ≤ T.F I (g.tilt t) := by
  by_cases h0 : x = 0
  · subst h0; rw [Coeff.star_zero]; exact bot_le
  · rw [T.star_F I (branch v 0 1) hx.1 h0 g]
    refine T.F_mono I (Strip.le_of_pos fun r hr => ?_)
    have hw := hx.2 h0 (branch v 0 1)
    rw [Strip.tilt_apply g (ht.trans hw) hr, Strip.tilt_apply g ht hr]
    gcongr

/-! ### Coupled `(m = 1)` step above `m = 0` at positive weight -/

/-- Positive-weight `m = 1` defect estimate on `H = P₀ ⊔ G` (with `m = 0` priced separately). -/
theorem eventually_priced_pos_step1 {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (s : Spectral.Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    {A : ℝ} (hA : (s.flag v).w / 2 ≤ A)
    (hcond : PosPairCond s.band v.resPrime (s.flag v)) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime,
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b)
        {I : Sector} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
        {α β : ∀ i, Y i →+ T.X i} {G : BProbe L I Y},
        T.Covers α G (A + (s.flag v).w / 2) →
        T.Covers β G (A - (s.flag v).w / 2) →
        (T.requests α β I s (pairBand v.resPrime s.band hcond.1) 1 U).defect
            (T.requests α β I s (pairBand v.resPrime s.band hcond.1) 0 U ⊔ G) ≤
          remainder s v A U (tile v.resPrime (pairBand v.resPrime s.band hcond.1) 1) -
          Module.finrank ℚ K *
            (((s.flag v).c / (v.resPrime.val : ℝ)) * (pairBand v.resPrime s.band hcond.1).width -
              (s.flag v).w * (pairBand v.resPrime s.band hcond.1).len) := by
  rcases hcond with ⟨hlo, hhi, hw_pos, hd_nn, hdc, hdw, hwc, hctau, hw2⟩
  let p := v.resPrime
  let f := s.flag v
  set D := pairBand p s.band hlo
  have hp : (1 : ℝ) < p.val := prime_gt p
  have hp0 : (0 : ℝ) < p.val := zero_lt_one.trans hp
  have hτ : 0 < threshold p 1 := threshold_pos p 1
  let τ := threshold p 1
  have hAm_nn : 0 ≤ A - f.w / 2 := sub_nonneg.mpr hA
  have hAp_nn : 0 ≤ A + f.w / 2 := by linarith [hw_pos]
  have hc_nn : 0 ≤ f.c := f.c_nonneg
  obtain ⟨r, x, nr, hr, wr, hx, hdx, er, ex⟩ := clearing_row' s v P
  have hx' : ‖x‖ ≤ 1 := hx.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc_nn))
  obtain ⟨y₀, hy₀_pos, hy₀_lt⟩ := NormedField.exists_norm_lt ℂ_[p]
    (lt_min (Real.exp_pos f.d)
      (one_div_pos.mpr (show 0 < 1 + ‖P.D r‖ from by positivity)))
  obtain ⟨hy₀_s, hy₀_r⟩ := le_min_iff.mp hy₀_lt.le
  have hy₀_1 : ‖y₀‖ ≤ 1 := hy₀_r.trans (div_le_self zero_le_one (by simp))
  have hry₀ : ‖y₀ * P.D r‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hy₀_pos.le).trans
      ((le_div_iff₀ (by positivity)).mp hy₀_r)
  let c₀ : Clearing s v P 0 := mkClearing' s v P hr nr wr hx hdx er ex hy₀_pos hy₀_1 hy₀_s hry₀ 0
  let c₁ : Clearing s v P 1 := mkClearing' s v P hr nr wr hx hdx er ex hy₀_pos hy₀_1 hy₀_s hry₀ 1
  set Z : ℝ := -Real.log ‖y₀‖
  have hZ0 : c₀.Z = Z := rfl
  have hZ1 : c₁.Z = Z := rfl
  have hZ_nn : 0 ≤ Z := neg_nonneg.mpr (Real.log_nonpos hy₀_pos.le hy₀_1)
  have htx0_at : P.AtLeast (P.teich 0 x) f.c := by
    simpa [factor] using atLeast_of_norm' P (P.isTeich_teich 0 x) 0 (emb v 1)
      (by rwa [P.ev_teich 0 (emb v 1) x hx'])
  have htx1_at : P.AtLeast (P.teich 1 x) (f.c / p.val) := by
    simpa [factor] using atLeast_of_norm' P (P.isTeich_teich 1 x) 1 (emb v 1)
      (by rwa [P.ev_teich 1 (emb v 1) x hx'])
  have htx0_p : P.AtLeast (P.teich 0 x) (f.c / p.val) :=
    ⟨htx0_at.1, fun hn i => (div_le_self hc_nn hp.le).trans (htx0_at.2 hn i)⟩
  obtain ⟨B₀, hB₀, hcont₀⟩ := c₀.contains
  obtain ⟨H₁, hdisc₁⟩ := c₁.discount
  obtain ⟨B₁, hB₁, hcont₁⟩ := c₁.contains
  let Umin : ℝ := max (H₁ / D.lo)
    (max (A - f.w / 2 + (Z + f.c / p.val + B₀) / D.lo)
      (A - f.w / 2 + ((Z + f.c) / p.val + B₁) / D.lo))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (D.hi * (A + f.w / 2) / τ)
  filter_upwards [eventually_ge_atTop Umin] with U hU
  have hU_H1 : H₁ ≤ D.lo * U := (div_le_iff₀' D.pos).mp ((le_max_left ..).trans hU)
  have hU_B0 : A - f.w / 2 + (Z + f.c / p.val + B₀) / D.lo ≤ U :=
    ((le_max_left ..).trans (le_max_right ..)).trans hU
  have hU_B1 : A - f.w / 2 + ((Z + f.c) / p.val + B₁) / D.lo ≤ U :=
    ((le_max_right ..).trans (le_max_right ..)).trans hU
  have hU0 : 0 ≤ U := by
    have hD0 := D.pos
    have : 0 ≤ A - f.w / 2 + (Z + f.c / p.val + B₀) / D.lo :=
      add_nonneg hAm_nn (div_nonneg (by positivity) hD0.le)
    linarith
  let Eneed : ℝ := max (D.hi * U + 2 * Z / p.val)
    (max (D.hi * (A + f.w / 2)) (D.hi * (A - f.w / 2) + (Z + f.c / p.val)))
  filter_upwards [ample_energy p Eneed, ample_shifts p 1,
    ample_ge p 0 1 (N₀ + 1), ample_rect p D hU0] with b hbE hm₁ hbge hrectU
  have hm₀ : 0 ≤ b.shifts := Nat.zero_le _
  have hbn_low : D.hi * (A + f.w / 2) ≤ ((b.n - 1 : ℕ) : ℝ) * τ := by
    have h1 : N₀ ≤ b.n - 1 := by have := hbge.2.2; omega
    have h2 : D.hi * (A + f.w / 2) < (N₀ : ℝ) * τ := (div_lt_iff₀ hτ).mp hN₀
    have h3 : (N₀ : ℝ) * τ ≤ ((b.n - 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hτ.le
    linarith
  have hEg1 : D.hi * U + 2 * Z / p.val ≤ b.energy := (le_max_left ..).trans hbE
  have hEfA : D.hi * (A + f.w / 2) ≤ b.energy :=
    (le_max_left ..).trans ((le_max_right ..).trans hbE)
  have hEq0 : D.hi * (A - f.w / 2) + (Z + f.c / p.val) ≤ b.energy :=
    (le_max_right ..).trans ((le_max_right ..).trans hbE)
  obtain ⟨fA, ofA, vfA⟩ := exists_affine_strip' (b := b) (D := D) (a := A + f.w / 2) (c := 0)
    hAp_nn le_rfl (by linarith)
  obtain ⟨f₁, of₁, vf₁⟩ := exists_affine_strip' (b := b) (D := D) (a := A - f.w / 2)
    (c := f.c / p.val) hAm_nn (by positivity) (by linarith)
  obtain ⟨q₀, oq₀, vq₀⟩ := exists_affine_strip' (b := b) (D := D) (a := A - f.w / 2)
    (c := Z + f.c / p.val) hAm_nn (by positivity) hEq0
  obtain ⟨g₁, og₁, vg₁⟩ := exists_affine_strip' (b := b) (D := D) (a := U)
    (c := 2 * Z / p.val) hU0 (by positivity) hEg1
  obtain ⟨h₁₁, oh₁₁, vh₁₁⟩ := exists_affine_strip' (b := b) (D := D) (a := A - f.w / 2)
    (c := (Z + f.c) / p.val) hAm_nn (by positivity)
    (by
      have hzp : Z / p.val ≤ Z := div_le_self hZ_nn hp.le
      rw [add_div]; linarith)
  obtain ⟨h₂₁, oh₂₁, vh₂₁⟩ := exists_affine_strip' (b := b) (D := D) (a := A - f.w / 2)
    (c := (Z + f.d) / p.val) hAm_nn (by positivity)
    (by
      have hzp : Z / p.val ≤ Z := div_le_self hZ_nn hp.le
      have hdp : f.d / p.val ≤ f.c / p.val := div_le_div_of_nonneg_right hdc hp0.le
      rw [add_div]; linarith)
  intro ι u L T I Y _ _ α β G ha hb
  set P₀ := T.requests α β I s D 0 U
  set P₁ := T.requests α β I s D 1 U
  set H := P₀ ⊔ G
  have hq0_le : q₀ ≤ (Strip.rect b D U).tilt B₀ := oq₀.le_tilt hB₀ fun r hr => by
    rw [vq₀ r hr, hrectU.of_mem hr]
    have : (Z + f.c / p.val) / r + B₀ / r ≤ (Z + f.c / p.val + B₀) / D.lo := by
      rw [← add_div]; exact div_le_div_of_nonneg_left (by positivity) D.pos hr.1
    linarith
  have hq0_pull : (T.block I 0 2 q₀).pull (T.common α β c₀) ≤ H :=
    (pull_mono _ (T.block_mono I 0 2 hq0_le)).trans
      ((requests_ge_block' T α β hm₀ c₀ le_rfl (hcont₀ hm₀ T I _)).trans le_sup_left)
  let y₁ := T.C.row α β 1 (P.teich 0 x)
  have hf1_eq_q0 : q₀.tilt Z = f₁ := by
    refine Strip.ext_pos fun r hr => ?_
    by_cases hD : r ∈ D
    · rw [Strip.tilt_apply q₀ hZ_nn hr, vq₀ r hD, vf₁ r hD]
      rw [show A - f.w / 2 + (Z + f.c / p.val) / r - Z / r = A - f.w / 2 + (f.c / p.val) / r by ring]
      exact max_eq_right (by positivity)
    · rw [Strip.tilt_apply q₀ hZ_nn hr, oq₀ hD, of₁ hD]
      simp [div_nonneg hZ_nn hr.le]
  have hy1_0 : (T.block I 0 1 f₁).pull y₁ ≤ H := by
    have hstar : T.C.star c₀.z (T.block I 0 1 q₀) = T.block I 0 1 f₁ := by
      rw [T.block_teich I 0 1 (branch v 0 1) c₀.teich c₀.ne, c₀.w, hZ0, factor, pow_zero, div_one,
        hf1_eq_q0]
    rw [← hstar, Coeff.row_star]
    have hmod : (T.block I 0 1 q₀).pull (T.C.row α β (c₀.z * 1) (c₀.z * P.teich 0 x)) ≤
        (T.block I 0 1 q₀).pull (T.common α β c₀) := by
      apply T.C.row_mod α β _ (T.kill_first I hm₀ q₀)
      · rw [mul_one, sub_self]; exact dvd_zero _
      · exact ⟨-c₀.t₁, by simp [c₀, mkClearing']⟩
    exact le_trans hmod (le_trans (pull_mono _ (T.block_one_le_two I 0 q₀)) hq0_pull)
  have hfA_le_f1 : fA ≤ f₁ := ofA.le fun r hr => by
    rw [vfA r hr, vf₁ r hr, zero_div, add_zero]
    have hr0 := D.mem_pos hr
    have hinv : s.band.hi⁻¹ ≤ (p.val * r)⁻¹ :=
      inv_anti₀ (mul_pos hp0 hr0) ((le_div_iff₀' hp0).mp hr.2.le)
    have : f.w ≤ (f.c / p.val) / r := by
      calc f.w ≤ f.c / s.band.hi := hwc
        _ = f.c * s.band.hi⁻¹ := div_eq_mul_inv ..
        _ ≤ f.c * (p.val * r)⁻¹ := mul_le_mul_of_nonneg_left hinv hc_nn
        _ = (f.c / p.val) / r := by field_simp
    linarith
  have hf1_tilt_fA : f₁.tilt τ ≤ fA := of₁.tilt_le hτ.le fun r hr => by
    rw [vf₁ r hr, vfA r hr, zero_div, add_zero]
    have hr0 := D.mem_pos hr
    have hdiff : (f.c / p.val) / r ≤ f.w + τ / r := by
      rw [← sub_le_iff_le_add, ← sub_div]
      rcases le_or_gt (f.c / p.val - τ) 0 with hn | hpos
      · exact (div_nonpos_of_nonpos_of_nonneg hn hr0.le).trans hw_pos.le
      · exact (div_le_div_of_nonneg_left hpos.le D.pos hr.1).trans hctau
    linarith
  have hfA_ceil : fA.Ceil (A + f.w / 2) :=
    ofA.ceil' hAp_nn fun r hr => by rw [vfA r hr, zero_div, add_zero]
  have hfA_low : fA.Low (((b.n - 1 : ℕ) : ℝ) * τ) := (ofA.low hfA_ceil).mono hbn_low
  have hstep : T.block I 1 1 f₁ ≤ T.block I 0 1 f₁ ⊔ T.F I fA :=
    block_one_step T I hm₀ hm₁ hfA_le_f1 hf1_tilt_fA hfA_low
  have hfA_y1 : (T.F I fA).pull y₁ ≤ G := by
    refine (T.C.row_le α β (T.F I fA) 1 (P.teich 0 x)).trans (sup_le ?_ ?_)
    · rw [Coeff.star_one]; exact ha _ (T.ceil_F I fA hfA_ceil)
    · have hcf : (fA.tilt f.c).Ceil (A - f.w / 2) := ofA.ceil_tilt hc_nn hAm_nn fun r hr => by
        rw [vfA r hr, zero_div, add_zero]
        have hr0 := D.mem_pos hr
        have hr_lt : r ≤ s.band.hi := hr.2.le.trans (div_le_self s.band.hi_pos.le hp.le)
        have : f.w ≤ f.c / r := hwc.trans (div_le_div_of_nonneg_left hc_nn hr0 hr_lt)
        linarith
      exact hb _ ((T.ceil_F I _ hcf).of_le (tilt_F_of_atLeast T I fA hc_nn htx0_at))
  have hy1_1 : (T.block I 1 1 f₁).pull y₁ ≤ H := by
    refine (pull_mono _ hstep).trans ?_
    rw [pull_sup]
    exact sup_le hy1_0 (hfA_y1.trans le_sup_right)
  have hP₁_le : P₁ ≤ (T.envelope c₁ I g₁).pull (T.common α β c₁) := by
    apply Finset.sup_le; intro τ' _
    let j := branch v 1 τ'
    have hne : c₁.z ^ 2 ≠ 0 := by
      intro h0
      have := congrArg (P.ev j) h0
      rw [map_pow, map_zero] at this
      exact pow_ne_zero _ (P.teich_ne c₁.teich c₁.ne _) this
    have ht : T.jet I j 2 (Strip.rect b D U) ≤ T.C.star (c₁.z ^ 2) (T.jet I j 2 g₁) := by
      rw [T.jet_teich I _ _ (P.teich_pow c₁.teich _) hne, Prism.w_pow, c₁.w, hZ1, factor,
        pow_one, Nat.cast_ofNat]
      refine T.jet_mono I _ _ (hrectU.onBand.le_tilt (by positivity) fun r hr => ?_)
      rw [hrectU.of_mem hr, vg₁ r hr]; exact le_of_eq (by dsimp [p]; ring)
    refine le_trans (pull_mono _ ht) (le_trans ?_ (pull_mono _ (T.le_envelope c₁ I g₁ (emb v τ'))))
    rw [Frame.common, Coeff.row_star, Coeff.row_star]
    exact T.C.row_mod α β _ (T.kill_jet I (s := j) hm₁ le_rfl _) (c₁.alpha τ') (c₁.beta τ')
  have hz1_at : P.AtLeast c₁.z (Z / p.val) :=
    ⟨c₁.teich, fun _ i => by rw [c₁.w, hZ1, factor, pow_one]⟩
  have hh11_tilt : h₁₁.tilt (Z / p.val) ≤ f₁ := oh₁₁.tilt_le (by positivity) fun r hr => by
    rw [vh₁₁ r hr, vf₁ r hr, add_div, add_div]; linarith
  have hP₁_short : (T.block I 1 1 h₁₁ ⊔ T.block I 1 2 h₂₁).pull (T.common α β c₁) ≤ H := by
    rw [pull_sup]
    refine sup_le ?_ ?_
    · have hcom_eq : T.common α β c₁ =
          T.C.row α β c₁.z (c₁.z * P.teich 0 x + c₁.z * (P.teich 1 x - P.teich 0 x) + P.xi 1 * c₁.t₁) := by
        unfold Frame.common; congr 1
        have ht01 : c₁.t₀ = c₁.z * P.teich 1 x := rfl
        rw [ht01]; ring
      rw [hcom_eq]
      refine le_trans (row_split_three' T.C α β (T.block I 1 1 h₁₁) _ _ _ _) (sup_le (sup_le ?_ ?_) ?_)
      · have h1 : (T.block I 1 1 h₁₁).pull (T.C.row α β c₁.z (c₁.z * P.teich 0 x)) =
            (T.C.star c₁.z (T.block I 1 1 h₁₁)).pull y₁ := by
          rw [Coeff.row_star]; congr 1; simp
        rw [h1]
        exact (pull_mono _ ((T.tilt_block I 1 1 h₁₁ hz1_at).trans (T.block_mono I 1 1 hh11_tilt))).trans hy1_1
      · refine le_trans (row_zero_left' T.C α β (T.block I 1 1 h₁₁) _) ?_
        rw [Coeff.star_mul]
        have hst : T.C.star c₁.z (T.block I 1 1 h₁₁) ≤ T.block I 1 1 f₁ :=
          (T.tilt_block I 1 1 h₁₁ hz1_at).trans (T.block_mono I 1 1 hh11_tilt)
        refine (pull_mono _ (T.C.star_mono _ hst)).trans ?_
        rw [sub_eq_add_neg]
        refine le_trans (pull_mono _ (T.C.star_add _ _ (T.block I 1 1 f₁))) ?_
        rw [pull_sup]
        have hcf : (f₁.tilt (f.c / p.val)).Ceil (A - f.w / 2) :=
          of₁.ceil_tilt (by positivity) hAm_nn fun r hr => by rw [vf₁ r hr]
        refine sup_le ?_ ?_
        · exact (hb _ ((T.ceil_block I 1 1 hcf).of_le (T.tilt_block I 1 1 f₁ htx1_at))).trans le_sup_right
        · exact (hb _ ((T.ceil_block I 1 1 hcf).of_le
            ((T.C.star_anti (T.stable_block I 1 1 f₁) (dvd_neg.mpr dvd_rfl)).trans
              (T.tilt_block I 1 1 f₁ htx0_p)))).trans le_sup_right
      · refine le_trans (row_zero_left' T.C α β (T.block I 1 1 h₁₁) _) ?_
        rw [Coeff.star_mul, T.kill_first I hm₁, Coeff.star_bot, pull_bot]; exact bot_le
    · unfold Frame.common
      refine le_trans (T.C.row_le α β (T.block I 1 2 h₂₁) _ _) (sup_le ?_ ?_)
      · have hca : (h₂₁.tilt (Z / p.val)).Ceil (A + f.w / 2) :=
          oh₂₁.ceil_tilt (by positivity) hAp_nn fun r hr => by
            rw [vh₂₁ r hr, add_div, add_div]
            have : (f.d / p.val) / r ≤ f.w := by
              rw [div_div]
              exact (div_le_div_of_nonneg_left hd_nn (mul_pos hp0 D.pos)
                (mul_le_mul_of_nonneg_left hr.1 hp0.le)).trans hdw
            linarith
        exact (ha _ ((T.ceil_block I 1 2 hca).of_le (T.tilt_block I 1 2 h₂₁ hz1_at))).trans le_sup_right
      · refine le_trans (pull_mono _ (T.C.star_add _ _ (T.block I 1 2 h₂₁))) ?_
        rw [pull_sup, Coeff.star_mul, T.cancel_block]
        refine sup_le ?_ ?_
        · have ht0 : P.AtLeast c₁.t₀ ((Z + f.c) / p.val) := by
            simpa [hZ1, factor, pow_one, f, p] using c₁.value
          have hcb : (h₂₁.tilt ((Z + f.c) / p.val)).Ceil (A - f.w / 2) :=
            oh₂₁.ceil_tilt (by positivity) hAm_nn fun r hr => by
              rw [vh₂₁ r hr]; have := D.mem_pos hr; gcongr
          exact (hb _ ((T.ceil_block I 1 2 hcb).of_le (T.tilt_block I 1 2 h₂₁ ht0))).trans le_sup_right
        · have ht1 : P.AtLeast c₁.t₁ ((Z + f.d) / p.val) := by
            simpa [hZ1, factor, pow_one, f, p] using c₁.deriv
          have hcb : (h₂₁.tilt ((Z + f.d) / p.val)).Ceil (A - f.w / 2) :=
            oh₂₁.ceil_tilt (by positivity) hAm_nn fun r hr => by rw [vh₂₁ r hr]
          exact (hb _ ((T.ceil_block I 1 1 hcb).of_le (T.tilt_block I 1 1 h₂₁ ht1))).trans le_sup_right
  have hh21_le : h₂₁ ≤ h₁₁ := oh₂₁.le fun r hr => by
    rw [vh₂₁ r hr, vh₁₁ r hr]; have := D.mem_pos hr; gcongr
  have hh11_le_g1 : h₁₁ ≤ g₁.tilt B₁ := oh₁₁.le_tilt hB₁ fun r hr => by
    rw [vh₁₁ r hr, vg₁ r hr]
    have hbnd : ((Z + f.c) / p.val + B₁) / r ≤ ((Z + f.c) / p.val + B₁) / D.lo :=
      div_le_div_of_nonneg_left (by positivity) D.pos hr.1
    rw [add_div] at hbnd
    have hr0 := D.mem_pos hr
    have : 0 ≤ (2 * Z / p.val) / r := by positivity
    linarith
  have hdef₁ : P₁.defect H ≤
      (Module.finrank ℚ K : ℝ) * (2 * (U - A) * D.len + f.w * D.len -
          ((f.c + f.d) / p.val) * D.width - 2 * s.δ v * (D.width / p.val)) +
        2 * Real.log (v.abv (discr K)) * (D.width / p.val) := by
    refine (defect_mono hP₁_le hP₁_short).trans ((defect_pull_le ..).trans ?_)
    have hsup_le : T.block I 1 1 h₁₁ ⊔ T.block I 1 2 h₂₁ ≤ T.envelope c₁ I g₁ :=
      le_trans (sup_le (le_trans (T.block_one_le_two I 1 h₁₁) (T.block_mono I 1 2 hh11_le_g1))
        (T.block_mono I 1 2 (le_trans hh21_le hh11_le_g1))) (hcont₁ hm₁ T I g₁)
    rw [defect_of_ge hsup_le, T.cap_blocks I hm₁ hh21_le]
    have hgh : g₁.High D H₁ := ⟨og₁, fun r hr => by
      rw [vg₁ r hr]
      have hr0 := D.mem_pos hr
      have : U ≤ U + 2 * Z / p.val / r := le_add_of_nonneg_right (by positivity)
      exact hU_H1.trans (mul_le_mul hr.1 this hU0 (D.mem_pos hr).le)⟩
    have hd1 := hdisc₁ hm₁ T I hgh
    rw [hZ1, factor, pow_one] at hd1
    have hag1 := area_const_add_inv' og₁ vg₁
    have hah1 := area_const_add_inv' oh₁₁ vh₁₁
    have hah2 := area_const_add_inv' oh₂₁ vh₂₁
    dsimp only [p, f] at hag1 hah1 hah2 ⊢
    linear_combination hd1 + (Module.finrank ℚ K : ℝ) * (2 * hag1 - hah1 - hah2)
  have hpsi1 := psi_tile1_eq_d ⟨hlo, hhi, hw_pos, hd_nn, hdc, hdw, hwc, hctau, hw2⟩
  refine hdef₁.trans ?_
  simp only [remainder, tile, factor, pow_one, Band.len_scale, Band.width_scale] at hpsi1 ⊢
  rw [hpsi1]
  exact le_of_eq (by ring)

/-! ### Main extended `flagOverlap` theorem -/

private theorem defect_finset_sum' {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {I : Sector} {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {α : Type} (d : Finset α) (f : α → BProbe L I X) (Q : BProbe L I X) :
    (d.sup f).defect Q ≤ ∑ i ∈ d, (f i).defect Q :=
  (defect_mono le_rfl (Finset.sup_le (f := fun _ => Q) (fun _ _ => le_rfl))).trans
    (defect_finset_sup d f (fun _ => Q))

private theorem build_bonus' {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b}
    [Profiles] {s : Spectral.Input K} {F : Fold v.resPrime s.band}
    {A U d bonus : ℝ} {c : Cut} {N : ℕ} [NeZero N]
    (h : Ready T) (hA : (s.flag v).w / 2 ≤ A) (hu : 0 ≤ U) (hd : 0 ≤ d)
    (hs : FlagOverlap.Sized F b d U)
    {e : ℕ} (he : s.band.hi * U ≤ e * Real.log v.resPrime.val) (hb : e * 2 ≤ b.n)
    (dvd : v.resPrime.val ^ (e * 2) ∣ N)
    (hg : FlagOverlap.gain s v A (F.loss P) + Module.finrank ℚ K * bonus ≤
      (FlagOverlap.meet T F c.J A U).cap) :
    Nonempty (FlagOverlapBonus L h.pos s c d A U (F.loss P) bonus N) := by
  have bd := pow_dvd_pow v.resPrime.val hb
  obtain ⟨Q, hq, ceil⟩ := FlagOverlap.descend (A := A) (I := c.J) T hu hs.shifts he bd
  let R := Q.pull (FlagOverlap.lower dvd)
  have hc : FlagOverlap.gain s v A (F.loss P) + Module.finrank ℚ K * bonus ≤ R.cap := by
    unfold R
    rwa [cap_pull _ _ (FlagOverlap.surj_lower ..),
      ← cap_pull (FlagOverlap.lower bd) Q (FlagOverlap.surj_lower ..), hq]
  have via {W : World L.series} {x : ScaledModel.overlapCoords s → W.Val (fun _ => 𝓞 K)}
      (hx : ∀ i, W.HasTapMod c d 0 (x i)) :
      FlagOverlap.Gets W c d R (FlagOverlap.reduceTuple _ W x) ↔
      FlagOverlap.Gets W c d (FlagOverlap.meet T F c.J A U) (FlagOverlap.reduceTuple _ W x) := by
    rw [← hq, FlagOverlap.gets_lower hd hx bd]
    exact FlagOverlap.gets_lower hd hx dvd
  refine ⟨⟨R.raw.shift (up d), ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [Probe.shift_tap, zero_add] using
      (Probe.shift_le_shift_iff (a := up d)).mpr R.floor
  · rw [add_comm d U, up_add, ← Probe.shift_tap]
    exact Probe.shift_le_shift_iff.mpr (ceil.pull hu _)
  · rw [Probe.cap, Probe.len_shift, add_sub_cancel_right, ← R.scale_cap]
    refine le_trans ?_ ((BProbe.scale_le L.U c.J).mpr hc)
    rw [BProbe.scale_apply, Asymptotic.const_le]; unfold FlagOverlap.gain; exact le_of_eq (by ring)
  · intro W x hx hf; exact (via hx).mpr (FlagOverlap.by_marker h hd hu hs hx hf)
  · intro W x hx hc ha hb; exact (via hx).mpr (FlagOverlap.by_taps hd hu hA hx hc ha hb)

/-- Unconditional upgraded `flagOverlap` with combined `pairBonusExt`. -/
theorem flagOverlap_pairExt {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
    (s : Spectral.Input K) (v : FinPlace K) (A : ℝ) (hA : (s.flag v).w / 2 ≤ A) :
    ∃ loss : ℝ, 0 ≤ loss ∧
    (∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.LeafPack hk s I t loss)) ∧
    (∀ᶠ U in atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
        (N : ℕ) [NeZero N] (_ : q ∣ N) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
        Nonempty (FlagOverlapBonus L hk s c d A U loss
          (pairBonusExt s.band v.resPrime (s.flag v)) N)) := by
  let p := v.resPrime
  by_cases hcond : PosPairCond s.band p (s.flag v)
  · have hlow : Jets.Lower K := Jets.lower K (Jets.prisms K)
    obtain ⟨P, hp⟩ := hlow v
    obtain ⟨F, hDp_mem, hDp_sh, hother_sh⟩ := pairFold_exists' p s.band hcond.1 hcond.2.1
    set Dp := pairBand p s.band hcond.1
    have hbon_eq := pairBonusExt_of_pos hcond
    refine ⟨F.loss P, F.loss_nonneg P, eventually_leaf hp F, ?_⟩
    have hother : ∀ᶠ U in atTop, ∀ᶠ b in ample p,
        ∀ D ∈ F.parts, D ≠ Dp → Priced s v P b A U D 0 := by
      apply double_finset; intro D _
      by_cases hD : D = Dp
      · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ hne => (hne hD).elim
      · exact (eventually_priced s v P hA D 0).mono fun _ hb => hb.mono fun _ hp0 _ => hp0
    have hp0 := eventually_priced s v P hA Dp 0
    have hp1 := eventually_priced_pos_step1 s v P hA hcond
    filter_upwards [eventually_ge_atTop 0, hp0, hp1, hother,
      F.eventually_active P 2 1 one_pos] with U hu hp0' hp1' ho hact
    obtain ⟨e, he⟩ := exists_nat_gt (s.band.hi * U / Real.log p.val)
    rw [div_lt_iff₀ (log_prime_pos _)] at he
    refine ⟨p.val ^ (e * 2), pow_pos p.prop.pos _, ?_⟩
    intro κ L hk N _ dvd c d hd
    obtain ⟨b, hp0'', hp1'', ho', hact', hsize, _, _, hbig⟩ :=
      (hp0'.and (hp1'.and (ho.and (hact.and ((FlagOverlap.eventually_sized F hd hu).and
        (ample_ge p 0 0 (e * 2))))))).exists
    simp only [Band.scale_one] at hact'
    obtain ⟨T, hr⟩ := hp L hk b
    refine build_bonus' ⟨hk, hr⟩ hA hu hd hsize he.le hbig dvd ?_
    have hdef : (FlagOverlap.marker T F c.J U).defect (FlagOverlap.taps A U) ≤
        remainder s v A U s.band - Module.finrank ℚ K * pairBonusExt s.band p (s.flag v) := by
      rw [← sum_remainder s v F, hbon_eq]
      have hterm : ∀ D ∈ F.parts,
          ((F.shifts D).sup fun m => Finset.univ.sup (FlagOverlap.want (s := s) T c.J U D m)).defect
            (FlagOverlap.taps A U) ≤
          (∑ m ∈ F.shifts D, remainder s v A U (tile p D m)) -
            if D = Dp then Module.finrank ℚ K *
              (((s.flag v).c / (p.val : ℝ)) * Dp.width - (s.flag v).w * Dp.len) else 0 := by
        intro D hD
        have hcovA : T.Covers (FlagOverlap.lit T (FlagOverlap.alpha s b))
            (FlagOverlap.taps (I := c.J) A U) (A + (s.flag v).w / 2) :=
          FlagOverlap.covers T _ (by linarith [(s.flag v).w_nonneg])
            (le_sup_of_le_right le_sup_left)
        have hcovB : T.Covers (FlagOverlap.lit T (FlagOverlap.beta s b))
            (FlagOverlap.taps (I := c.J) A U) (A - (s.flag v).w / 2) :=
          FlagOverlap.covers T _ (sub_nonneg.mpr hA) (le_sup_of_le_right le_sup_right)
        by_cases hDeq : D = Dp
        · subst hDeq
          rw [hDp_sh]; simp only [↓reduceIte, Finset.sup_insert, Finset.sup_singleton,
            Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
          set P₀ := T.requests (FlagOverlap.lit T (FlagOverlap.alpha s b))
            (FlagOverlap.lit T (FlagOverlap.beta s b)) c.J s Dp 0 U
          set P₁ := T.requests (FlagOverlap.lit T (FlagOverlap.alpha s b))
            (FlagOverlap.lit T (FlagOverlap.beta s b)) c.J s Dp 1 U
          have h01 : Finset.univ.sup (FlagOverlap.want (s := s) T c.J U Dp 0) ⊔
              Finset.univ.sup (FlagOverlap.want (s := s) T c.J U Dp 1) ≤
              FlagOverlap.taps A U ⊔ (P₀ ⊔ P₁) :=
            sup_le ((FlagOverlap.supply_slot T (A := A) hu Dp 0).trans (sup_le_sup_left le_sup_left _))
              ((FlagOverlap.supply_slot T (A := A) hu Dp 1).trans (sup_le_sup_left le_sup_right _))
          refine (defect_mono h01 le_rfl).trans ?_
          rw [sup_comm, defect, sup_right_idem, ← defect]
          have hd0 := hp0'' T hcovA hcovB
          have hd1 := hp1'' T hcovA hcovB
          exact (defect_sup_pair' P₀ P₁ _).trans (by linarith)
        · rw [hother_sh D hD hDeq, ite_eq_right_iff.mpr (fun h => (hDeq h).elim), sub_zero,
            Finset.sup_singleton, Finset.sum_singleton]
          refine (defect_mono (FlagOverlap.supply_slot T (A := A) hu D 0) le_rfl).trans ?_
          rw [sup_comm, defect, sup_right_idem, ← defect]
          exact ho' D hD hDeq T hcovA hcovB
      refine (defect_finset_sum' F.parts _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' F.parts Dp]; simp only [hDp_mem, ↓reduceIte]
      exact le_of_eq (by ring)
    rw [defect_inf, FlagOverlap.cap_marker, T.cap_mark hact' c.J (by decide) le_rfl,
      remainder, Nat.cast_ofNat] at hdef
    rw [FlagOverlap.gain, FlagOverlap.meet]
    linear_combination hdef
  · obtain ⟨loss, hl, hleaf, hov⟩ := flagOverlap_pair s v A hA
    refine ⟨loss, hl, hleaf, hov.mono fun U hU => ?_⟩
    obtain ⟨q, hq, hf⟩ := hU
    exact ⟨q, hq, fun L hk N _ dvd c d hd => by
      rw [pairBonusExt_of_not_pos hcond]
      exact hf L hk N dvd c d hd⟩

end JSP000780.PosPairOverlap
