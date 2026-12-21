module
public import OAI.NumberTheory.Beal.JetBounds.FlagOverlap
public import OAI.NumberTheory.Beal.Jets.Lower
public import OAI.NumberTheory.Beal.Jets.PrismConstruction

@[expose] public section

/-!
# Pair-Overlap Local Jet Estimate (Beal Lemma 4.2(ii) at Zero Weight)

For any prime `p`, finite place `v ∣ p` of a Galois number field `K`, and zero-weight flag
`f = s.flag v` (`f.w = 0`), this module upgrades `OAI.NumberTheory.Beal.Jets.flagOverlap` on
frequency bands `I` satisfying `p * I.lo < I.hi ≤ p ^ 2 * I.lo` by coupling the `(m = 0)` and
`(m = 1)` Frobenius shifts over the overlapping sub-band `D = [I.lo, I.hi / p)`.

Two zero-weight regimes are covered:
1. `-log p ≤ f.d < 0` (used for odd `c` at `p = 2`, where `f.w = 0, f.c = 0, f.d = -log 2`,
   giving `pairBonusCoeff 2 f = log 2` and raising the isolated `-1` gain to `-1 / (q - 1)`).
2. `f.d = 0, f.c ≥ 0` (used for the `v_2(c) = 4` short slot at `p = 2`, where
   `f.w = 0, f.c = log 2, f.d = 0`, giving `pairBonusCoeff 2 f = log 2 / 2`).
-/

noncomputable section
set_option autoImplicit false

namespace JSP000780.PairOverlap

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField Profile MeasureTheory Spectral
open ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

/-! ### Bonus coefficient and band bonus -/

/-- Extra per-reciprocal-frequency jet gain from coupling `(m = 0, m = 1)` at a zero-weight flag. -/
def pairBonusCoeff (p : Nat.Primes) (f : Flag) : ℝ :=
  if f.w = 0 then
    let τ := threshold p 1
    if -Real.log p.val ≤ f.d ∧ f.d < 0 then
      (-f.d) + (-f.d) / (p.val : ℝ) - max 0 (-f.d - τ)
    else if f.d = 0 then
      min τ (f.c / (p.val : ℝ))
    else 0
  else 0

theorem pairBonusCoeff_nonneg (p : Nat.Primes) (f : Flag) : 0 ≤ pairBonusCoeff p f := by
  unfold pairBonusCoeff
  dsimp only
  have hp : (0 : ℝ) < p.val := zero_lt_one.trans (prime_gt p)
  have hτ : 0 < threshold p 1 := threshold_pos p 1
  split_ifs with hw hd1 hd2
  · have hmax : max 0 (-f.d - threshold p 1) ≤ -f.d := max_le (by linarith) (by linarith)
    have hdiv : 0 ≤ (-f.d) / (p.val : ℝ) := div_nonneg (by linarith) hp.le
    linarith
  · exact le_min hτ.le (div_nonneg f.c_nonneg hp.le)
  · exact le_rfl
  · exact le_rfl

theorem pairBonusCoeff_null (p : Nat.Primes) {f : Flag} (hf : f.Null) :
    pairBonusCoeff p f = 0 := by
  rcases hf with ⟨hw, hc, hd⟩
  have hτ : 0 ≤ threshold p 1 := (threshold_pos p 1).le
  simp [pairBonusCoeff, hw, hc, hd, hτ]

/-- Extra integrated jet gain on a band `I` at prime `p` and flag `f`. -/
def pairBonus (I : Band) (p : Nat.Primes) (f : Flag) : ℝ :=
  if (p.val : ℝ) * I.lo < I.hi ∧ I.hi ≤ (p.val : ℝ) ^ 2 * I.lo then
    pairBonusCoeff p f * (1 / I.lo - (p.val : ℝ) / I.hi)
  else 0

theorem pairBonus_nonneg (I : Band) (p : Nat.Primes) (f : Flag) : 0 ≤ pairBonus I p f := by
  unfold pairBonus
  split_ifs with h
  · refine mul_nonneg (pairBonusCoeff_nonneg p f) ?_
    have hhi : 0 < I.hi := I.hi_pos
    have hlo : 0 < I.lo := I.pos
    rw [sub_nonneg, div_le_div_iff₀ hhi hlo, one_mul]
    exact h.1.le
  · exact le_rfl

theorem pairBonus_null (I : Band) (p : Nat.Primes) {f : Flag} (hf : f.Null) :
    pairBonus I p f = 0 := by
  simp [pairBonus, pairBonusCoeff_null p hf]

/-- `FlagOverlap` certificate with an additive per-place spectral bonus `bonus`. -/
structure FlagOverlapBonus {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (s : Spectral.Input K)
    (c : Cut) (d U₀ U loss bonus : ℝ) (N : ℕ) [NeZero N] where
  probe : Probe L.series c.J (fun _ => ScaledModel.overlapCoords s → ModO K N)
  floor : Probe.tap (up d) ≤ probe
  ceil : probe ≤ Probe.tap (up (d + U))
  le_cap : Asymptotic.const L.U (c.J.mass *
    (Module.finrank ℚ K * (2 * s.band.len * U₀ + (s.flag v).psi s.band + bonus +
        2 * s.band.width * s.δ v) -
      2 * s.band.width * Real.log (v.abv (discr K)) -
      4 * loss)) ≤ probe.cap (up d)
  by_marker {W : World L.series} (x : ScaledModel.overlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (feed : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (d + U) (x (.inl (s.slot τ)))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))
  by_taps {W : World L.series} (x : ScaledModel.overlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (cipher : ∀ i, W.HasTapMod c (d + U) 0 (x (.inl i) - ∑ j, s.L i j • x (.inr j)))
      (alpha : W.HasTapMod c (d + (U₀ + (s.flag v).w / 2)) 0
        (∑ j, (s.flag v).α j • x (.inr j)))
      (beta : W.HasTapMod c (d + (U₀ - (s.flag v).w / 2)) 0
        (∑ j, (s.flag v).β j • x (.inr j))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))

def FlagOverlapBonus.ofZero {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {hk : 0 < κ} {s : Spectral.Input K}
    {c : Cut} {d U₀ U loss : ℝ} {N : ℕ} [NeZero N]
    (P : L.FlagOverlap hk s c d U₀ U loss N) :
    FlagOverlapBonus L hk s c d U₀ U loss 0 N where
  probe := P.probe
  floor := P.floor
  ceil := P.ceil
  le_cap := by simpa only [add_zero] using P.le_cap
  by_marker := P.by_marker
  by_taps := P.by_taps

def FlagOverlapBonus.toFlagOverlap {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {hk : 0 < κ} {s : Spectral.Input K}
    {c : Cut} {d U₀ U loss bonus : ℝ} {N : ℕ} [NeZero N]
    (hb : 0 ≤ bonus) (P : FlagOverlapBonus L hk s c d U₀ U loss bonus N) :
    L.FlagOverlap hk s c d U₀ U loss N where
  probe := P.probe
  floor := P.floor
  ceil := P.ceil
  le_cap := by
    refine le_trans ?_ P.le_cap
    rw [Asymptotic.const_le]
    have hm : 0 ≤ c.J.mass := c.J.mass_pos.le
    have hrk : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    have hmb : 0 ≤ c.J.mass * (Module.finrank ℚ K * bonus) := mul_nonneg hm (mul_nonneg hrk hb)
    linarith
  by_marker := P.by_marker
  by_taps := P.by_taps

/-! ### Explicit `p`-shift fold on `p * I.lo < I.hi ≤ p^2 * I.lo` -/

section PairFold

variable (p : Nat.Primes) (I : Band)

def pairBand (hlo : (p.val : ℝ) * I.lo < I.hi) : Band :=
  ⟨I.lo, I.hi / p.val, I.pos, (lt_div_iff₀' (zero_lt_one.trans (prime_gt p))).mpr hlo⟩

theorem pairBand_width (hlo : (p.val : ℝ) * I.lo < I.hi) :
    (pairBand p I hlo).width = 1 / I.lo - (p.val : ℝ) / I.hi := by
  simp [pairBand, Band.width, one_div, inv_div]

private theorem pairFold_exists (hlo : (p.val : ℝ) * I.lo < I.hi)
    (hhi : I.hi ≤ (p.val : ℝ) ^ 2 * I.lo) :
    ∃ F : Fold p I, pairBand p I hlo ∈ F.parts ∧
      F.shifts (pairBand p I hlo) = {0, 1} ∧
      ∀ D ∈ F.parts, D ≠ pairBand p I hlo → F.shifts D = {0} := by
  set Dp := pairBand p I hlo
  have hp : (1 : ℝ) < p.val := prime_gt p
  have hp0 : (0 : ℝ) < p.val := zero_lt_one.trans hp
  have hDp_hi : I.hi / p.val ≤ p.val * I.lo := by
    rw [div_le_iff₀' hp0]; nlinarith
  have hDp_sub : Dp ≤ Jets.base p I := Band.le_iff.mpr ⟨le_rfl, hDp_hi⟩
  have hDp_iff : ∀ r ∈ Dp, ∀ m, factor p m * r ∈ I ↔ m ∈ ({0, 1} : Finset ℕ) := by
    intro r hr m
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hr_lo : I.lo ≤ r := hr.1
    have hr_hi : r < I.hi / p.val := hr.2
    have hfac_lo : I.lo ≤ factor p m * r :=
      hr_lo.trans (le_mul_of_one_le_left (I.pos.trans_le hr_lo).le (one_le_pow₀ hp.le))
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
      have hge : (p.val : ℝ) ^ 2 ≤ factor p (m + 2) := by
        unfold factor
        exact pow_le_pow_right₀ hp.le (by omega)
      exact hm.2.not_ge (hhi.trans (mul_le_mul hge hr_lo I.pos.le ((sq_nonneg _).trans hge)))
  rcases hDp_hi.eq_or_lt with heq | hlt
  · refine ⟨⟨{Dp}, ?_, ?_, by simp, fun _ => {0, 1}, ?_⟩, by simp, rfl, by simp⟩
    · simp [hDp_sub]
    · intro r hr
      refine ⟨Dp, by simp, hr.1, ?_⟩
      exact hr.2.trans_eq heq.symm
    · intro D hD r hr m
      obtain rfl := Finset.mem_singleton.mp hD
      exact hDp_iff r hr m
  · let Ds : Band := ⟨I.hi / p.val, p.val * I.lo, div_pos I.hi_pos hp0, hlt⟩
    have hDs_sub : Ds ≤ Jets.base p I := Band.le_iff.mpr ⟨Dp.lt.le, le_rfl⟩
    have hdisj : Disjoint (Dp : Set ℝ) (Ds : Set ℝ) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1.2.not_ge h2.1
    have hne : Dp ≠ Ds := fun h => Dp.lt.ne (congrArg Band.lo h)
    refine ⟨⟨{Dp, Ds}, by simp [hDp_sub, hDs_sub], ?_, ?_,
      fun D => if D = Dp then {0, 1} else {0}, ?_⟩, by simp, by simp, ?_⟩
    · intro r hr
      rcases lt_or_ge r (I.hi / p.val) with h1 | h1
      · exact ⟨Dp, by simp, hr.1, h1⟩
      · exact ⟨Ds, by simp, h1, hr.2⟩
    · simp [Set.pairwiseDisjoint_insert, hdisj]
    · intro D hD r hr m
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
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
          have hge : (p.val : ℝ) ≤ factor p (m + 1) := by
            unfold factor
            exact le_self_pow₀ hp.le (by omega)
          have hmul : I.hi ≤ (p.val : ℝ) * r := (div_le_iff₀' hp0).mp hr.1
          exact hm.2.not_ge (hmul.trans (mul_le_mul_of_nonneg_right hge
            ((div_pos I.hi_pos hp0).trans_le hr.1).le))
    · intro D _ hDn
      simp [hDn]

end PairFold

/-! ### `BProbe`-dual shift transfer (`m = 0 → m = 1`) -/

section ShiftTransfer

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}

private lemma strip_tilt_anti {f : Strip b} {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h : t₁ ≤ t₂) :
    f.tilt t₂ ≤ f.tilt t₁ := by
  refine Strip.le_of_pos fun r hr => ?_
  rw [Strip.tilt_apply f (h1.trans h) hr, Strip.tilt_apply f h1 hr]
  gcongr

private lemma strip_tilt_tilt {f : Strip b} {t₁ t₂ : ℝ} (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) :
    (f.tilt t₁).tilt t₂ ≤ f.tilt (t₁ + t₂) := by
  refine Strip.le_of_pos fun r hr => ?_
  rw [Strip.tilt_apply _ h2 hr, Strip.tilt_apply _ h1 hr, Strip.tilt_apply _ (add_nonneg h1 h2) hr]
  rw [max_le_iff]
  refine ⟨le_max_left .., ?_⟩
  rw [sub_le_iff_le_add, max_le_iff]
  constructor
  · have : 0 ≤ t₂ / r := div_nonneg h2 hr.le
    linarith [le_max_left (0 : ℝ) (f r - (t₁ + t₂) / r)]
  · have : f r - (t₁ + t₂) / r ≤ max 0 (f r - (t₁ + t₂) / r) := le_max_right ..
    have hdiv : (t₁ + t₂) / r = t₁ / r + t₂ / r := add_div ..
    linarith

private lemma atLeast_teich_p (P : Prism p K) (m : ℕ) :
    P.AtLeast (P.teich m p.val) (threshold p m) := by
  refine ⟨P.isTeich_teich m p.val, fun _ i => ?_⟩
  let s : OAI.NumberTheory.Beal.Jets.Slot p K := (m, Classical.ofNonempty)
  have he : P.ev s (P.teich m p.val) = p.val :=
    P.ev_teich m s.2 _ (by rw [cp_norm_p]; exact inv_le_one_of_one_le₀ (prime_gt p).le)
  rw [P.teich_w (P.isTeich_teich m p.val) i s, Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]
  rfl

private lemma star_xi0_block1 {v : FinPlace K} {b : Budget v.resPrime} {P : Prism v.resPrime K}
    (T : Frame L P b) (I : Sector) (hm₁ : 1 ≤ b.shifts) (f : Strip b) :
    T.C.star (P.xi 0) (T.block I 1 1 f) ≤ T.block I 1 1 (f.tilt (threshold v.resPrime 1)) := by
  have heq : P.xi 0 = P.xi 1 + (P.teich 1 v.resPrime.val + -(P.teich 0 v.resPrime.val)) := by
    rw [P.xi_def 0, P.xi_def 1]; ring
  rw [heq]
  have h1 : T.C.star (P.xi 1) (T.block I 1 1 f) ≤ T.block I 1 1 (f.tilt (threshold v.resPrime 1)) := by
    rw [T.kill_first I hm₁ f]; exact bot_le
  have h2 : T.C.star (P.teich 1 v.resPrime.val) (T.block I 1 1 f) ≤
      T.block I 1 1 (f.tilt (threshold v.resPrime 1)) :=
    T.tilt_block I 1 1 f (atLeast_teich_p P 1)
  have h3 : T.C.star (-(P.teich 0 v.resPrime.val)) (T.block I 1 1 f) ≤
      T.block I 1 1 (f.tilt (threshold v.resPrime 1)) := by
    refine le_trans (T.C.star_anti (T.stable_block I 1 1 f) (dvd_neg.mpr dvd_rfl)) ?_
    refine le_trans (T.tilt_block I 1 1 f (atLeast_teich_p P 0)) (T.block_mono I 1 1 ?_)
    exact strip_tilt_anti (threshold_pos v.resPrime 1).le
      (by rw [threshold_zero]; exact threshold_le v.resPrime 1)
  have ha2 := T.C.star_add (P.teich 1 v.resPrime.val) (-(P.teich 0 v.resPrime.val)) (T.block I 1 1 f)
  have ha1 := T.C.star_add (P.xi 1) (P.teich 1 v.resPrime.val + -(P.teich 0 v.resPrime.val))
    (T.block I 1 1 f)
  exact le_trans ha1 (sup_le h1 (le_trans ha2 (sup_le h2 h3)))

private lemma star_xi0_pow_block1 {v : FinPlace K} {b : Budget v.resPrime} {P : Prism v.resPrime K}
    (T : Frame L P b) (I : Sector) (hm₁ : 1 ≤ b.shifts)
    (f : Strip b) (k : ℕ) :
    T.C.star (P.xi 0 ^ k) (T.block I 1 1 f) ≤
      T.block I 1 1 (f.tilt ((k : ℝ) * threshold v.resPrime 1)) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, Strip.tilt_zero, Coeff.star_one]
  | succ k ih =>
    rw [pow_succ, Coeff.star_mul]
    have hτ : 0 ≤ threshold v.resPrime 1 := (threshold_pos v.resPrime 1).le
    have hkτ : 0 ≤ (k : ℝ) * threshold v.resPrime 1 := mul_nonneg (Nat.cast_nonneg k) hτ
    have ht : (f.tilt ((k : ℝ) * threshold v.resPrime 1)).tilt (threshold v.resPrime 1) ≤
        f.tilt (((k + 1 : ℕ) : ℝ) * threshold v.resPrime 1) := by
      refine (strip_tilt_tilt hkτ hτ).trans_eq ?_
      congr 1; push_cast; ring
    refine le_trans (T.C.star_mono (P.xi 0) ih) ?_
    refine le_trans (star_xi0_block1 T I hm₁ (f.tilt ((k : ℝ) * threshold v.resPrime 1))) ?_
    exact T.block_mono I 1 1 ht

/-- One-step Frobenius shift transfer of first-layer block probes (`m = 0 → m = 1`). -/
theorem block_one_step {v : FinPlace K} {b : Budget v.resPrime} {P : Prism v.resPrime K}
    (T : Frame L P b) (I : Sector)
    (hm₀ : 0 ≤ b.shifts) (hm₁ : 1 ≤ b.shifts) {f₀ f₁ : Strip b}
    (hle : f₀ ≤ f₁) (htilt : f₁.tilt (threshold v.resPrime 1) ≤ f₀)
    (hlow : f₀.Low (((b.n - 1 : ℕ) : ℝ) * threshold v.resPrime 1)) :
    T.block I 1 1 f₁ ≤ T.block I 0 1 f₁ ⊔ T.F I f₀ := by
  have hbn : 1 ≤ b.n := le_trans (by decide) b.big
  have hkill : T.C.star (P.xi 0 ^ (b.n - 1)) (T.block I 1 1 f₀) = ⊥ := by
    rw [← le_bot_iff]
    refine (star_xi0_pow_block1 T I hm₁ f₀ (b.n - 1)).trans ?_
    rw [Strip.tilt_eq_bot hlow, Frame.block_bot]
  have hker0 : T.block I 1 1 f₀ ≤ T.C.star (P.xi 0) (T.F I f₀) := by
    have h1 : T.block I 1 1 f₀ ≤ T.C.ker (P.xi 0 ^ (b.n - 1)) (T.F I f₀) :=
      T.C.le_ker.mpr ⟨T.block_le I 1 1 f₀, hkill⟩
    have h2 := (T.full I hm₀ f₀).ker_pow (i := b.n - 1) (by omega)
    rw [show b.n - (b.n - 1) = 1 by omega, pow_one] at h2
    exact h1.trans_eq h2
  have hstep : T.C.star (P.xi 0) (T.block I 1 1 f₁) ≤ T.C.star (P.xi 0) (T.F I f₀) :=
    (star_xi0_block1 T I hm₁ f₁).trans ((T.block_mono I 1 1 htilt).trans hker0)
  let B := T.block I 0 1 f₁ ⊔ T.F I f₀
  let B' := B ⊔ T.block I 1 1 f₁
  have hker_eq : T.C.ker (P.xi 0) (T.F I f₁) = T.block I 0 1 f₁ := by
    have h := (T.block_eq_ker I hm₀ (by decide : 1 ≤ 2) f₁).symm
    rwa [pow_one] at h
  have hB'_le : B' ≤ T.F I f₁ :=
    sup_le (sup_le (T.block_le I 0 1 f₁) (T.F_mono I hle)) (T.block_le I 1 1 f₁)
  have hkerB : T.C.ker (P.xi 0) B = T.block I 0 1 f₁ := by
    rw [← hker_eq]
    exact T.C.ker_interval (hker_eq.trans_le le_sup_left) (le_sup_left.trans hB'_le)
  have hkerB' : T.C.ker (P.xi 0) B' = T.block I 0 1 f₁ := by
    rw [← hker_eq]
    exact T.C.ker_interval (hker_eq.trans_le (le_sup_left.trans le_sup_left)) hB'_le
  have hstarB' : T.C.star (P.xi 0) B' = T.C.star (P.xi 0) B := by
    change T.C.star (P.xi 0) (B ⊔ T.block I 1 1 f₁) = _
    rw [Coeff.star_sup, sup_eq_left]
    exact hstep.trans (T.C.star_mono _ le_sup_right)
  have hcap : B'.cap ≤ B.cap := by
    rw [← T.C.cap_add (P.xi 0), ← T.C.cap_add (P.xi 0) B, hstarB', hkerB', hkerB]
  have heq : B = B' := eq_of_cap_le le_sup_left hcap
  exact le_sup_right.trans_eq heq.symm

end ShiftTransfer

/-! ### Coupled `(m = 0, m = 1)` clearing and defect bound -/

section CoupledClearing

variable {K : Type} [Field K] [NumberField K]

private lemma emb_surj [IsGalois ℚ K] (v : FinPlace K) :
    Function.Surjective (emb v) := by
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun σ τ h => ?_, ?_⟩).2
  · apply inv_injective
    ext x
    apply v.embedding.injective
    exact (algebraMap _ ℂ_[v.resPrime]).injective (DFunLike.congr_fun h x)
  · rw [NumberField.Embeddings.card, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]

private theorem requests_ge_block [IsGalois ℚ K]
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
  obtain ⟨τ, rfl⟩ := emb_surj v σ
  rw [Frame.common, Coeff.row_star]
  have hmod := T.C.row_mod α β (T.jet I (branch v m τ) 2 k)
    (T.kill_jet I (s := branch v m τ) hm le_rfl k)
    (by simpa [neg_sub] using (c.alpha τ).neg_right)
    (by simpa [neg_sub] using (c.beta τ).neg_right)
  refine hmod.trans ?_
  rw [← Coeff.row_star]
  have hle : T.C.star (c.z ^ 2) (T.jet I (branch v m τ) 2 k) ≤
      T.jet I (branch v m τ) 2 (Strip.rect b D U) :=
    (T.C.star_le (T.stable_jet I _ _ _) _).trans (T.jet_mono I _ _ hk)
  refine (pull_mono _ hle).trans ?_
  exact Finset.le_sup_of_le (Finset.mem_univ τ) le_rfl

private def prismDerivation {p : Nat.Primes} (P : Prism p K) : Jet p.val where
  D x := P.D x
  add x y := by
    rw [show ((x + y : PadicAlgCl p) : ℂ_[p]) = _ from map_add (algebraMap _ ℂ_[p]) x y]
    simpa using! P.D_add x y
  mul x y := by
    rw [show ((x * y : PadicAlgCl p) : ℂ_[p]) = _ from map_mul (algebraMap _ ℂ_[p]) x y]
    simpa using! P.D_mul x y

private theorem clearing_row (s : Spectral.Input K) (v : FinPlace K) (P : Prism v.resPrime K) :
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
    rw [s.slot_eq]
    simp [emb_apply, e, y]
  refine ⟨e (f.pivot y), e (f.slope y), (map_ne_zero e).mpr ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_e]; exact (f.abv_pivot_le ..).trans (max_le (v.abv_le_one _) (v.abv_le_one _))
  · rw [norm_e]; exact (s.fits v).delta_eq.symm
  · rw [norm_e]; exact (s.fits v).abv_slope
  · exact (s.fits v).der_slope (prismDerivation P)
  · intro τ; simp [hot, Flag.pivot, k, f]
  · intro τ
    rw [← map_mul, Flag.slope, mul_div_cancel₀ _ ne]
    simp [cold, Flag.cross, k, f]

private theorem atLeast_of_norm {p : Nat.Primes} (P : Prism p K) {t : P.R} (ht : P.isTeich t)
    (m : ℕ) (σ : K →+* ℂ_[p]) {c : ℝ} (h : ‖P.ev (m, σ) t‖ ≤ Real.exp (-c)) :
    P.AtLeast t (c / factor p m) := by
  refine ⟨ht, fun hn i => ?_⟩
  rw [P.teich_w ht i (m, σ)]
  have he := Real.log_le_log (norm_pos_iff.mpr (P.teich_ne ht hn _)) h
  rw [Real.log_exp, ← neg_le_neg_iff, neg_neg] at he
  exact div_le_div_of_nonneg_right he (factor_pos ..).le

private def mkClearing (s : Spectral.Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    {r x y : ℂ_[v.resPrime]} (hr : ‖r‖ ≤ 1) (nr : r ≠ 0) (wr : -Real.log ‖r‖ = s.δ v)
    (hx : ‖x‖ ≤ Real.exp (-(s.flag v).c)) (hdx : ‖P.D x‖ ≤ Real.exp (-(s.flag v).d))
    (er : ∀ τ, emb v τ (hot s v τ) = r) (ex : ∀ τ, emb v τ (cold s v τ) = r * x)
    (hp : 0 < ‖y‖) (hy' : ‖y‖ ≤ 1) (hys : ‖y‖ ≤ Real.exp (s.flag v).d)
    (hry : ‖y * P.D r‖ ≤ 1) (m : ℕ) : Clearing s v P m := by
  let Z := -Real.log ‖y‖
  have hx' : ‖x‖ ≤ 1 := hx.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (s.flag v).c_nonneg))
  have ey : ‖y‖ = Real.exp (-Z) := by rw [show -Z = Real.log ‖y‖ from neg_neg _, Real.exp_log hp]
  have shift : 0 ≤ Z + (s.flag v).d := by
    rw [ey, Real.exp_le_exp] at hys; linarith
  have sm {a : ℂ_[v.resPrime]} {c : ℝ} (ha : ‖a‖ ≤ Real.exp (-c)) :
      ‖y * a‖ ≤ Real.exp (-(Z + c)) := by
    rw [norm_mul, neg_add, Real.exp_add, ← ey]
    exact mul_le_mul_of_nonneg_left ha hp.le
  have hxy : ‖y * P.D x‖ ≤ 1 :=
    (sm hdx).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr shift))
  let z := P.teich m y
  have ez (σ) : P.ev (m, σ) z = y := P.ev_teich _ _ _ hy'
  let a := z * P.teich m r + P.xi m * P.teich m (y * P.D r)
  have ea (σ) : P.ev (m, σ) a = y * r := by
    have e : P.ev (m, σ) (P.xi m) = 0 := (P.ker ..).mpr (P.eta_dvd_xi _)
    unfold a
    rw [map_add, map_mul, map_mul, ez, P.ev_teich _ _ _ hr, e, zero_mul, add_zero]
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
  · intro ρ
    rw [Prism.w, ea, norm_mul, Real.log_mul hp.ne' (norm_ne_zero_iff.mpr nr), neg_add, wr]
    rfl
  · intro h0; exact ny (by rw [← ez σ, h0, map_zero])
  · intro i
    rw [P.teich_w tz i (m, σ), Prism.w, ez]
    rfl
  · refine atLeast_of_norm P (P.teich_mul tz (P.isTeich_teich ..)) m σ ?_
    rw [map_mul, ez, P.ev_teich _ _ _ hx']
    exact sm hx
  · refine atLeast_of_norm P (P.isTeich_teich ..) m σ ?_
    rw [P.ev_teich _ _ _ hxy]
    exact sm hdx
  · intro τ
    rw [sq z, mul_assoc, mul_comm a, ← mul_sub]
    exact dvd_mul_of_dvd_right (dv τ) _
  · intro τ
    let t := t₀ + P.xi m * t₁
    have h : P.eta (branch v m τ) ^ 2 ∣ z * P.of (cold s v τ) - P.of (hot s v τ) * t :=
      P.clear _ _ _ x y hx' hy' hxy ((ex τ).trans (by rw [← er τ]; rfl))
    have := dvd_add (dvd_mul_of_dvd_right h z) (dvd_mul_of_dvd_left (dv τ) t)
    rw [mul_sub, sub_mul, mul_assoc z (P.of (hot s v τ)), sub_add_sub_cancel,
      ← mul_assoc, ← sq] at this
    exact this

private lemma area_const_add_inv {p : Nat.Primes} {b : Budget p} {D : Band} {g : Strip b}
    (hg : g.On D) {a c : ℝ} (hval : ∀ r ∈ D, g r = a + c / r) :
    g.area = a * D.len + c * D.width := by
  rw [hg.area_eq, setIntegral_congr_fun D.measurableSet hval]
  have ha : IntegrableOn (fun _ : ℝ => a) D logHaar := integrableOn_const D.logHaar_lt_top.ne
  have hc : IntegrableOn (fun r : ℝ => c * r⁻¹) D logHaar := D.integrable_inv.const_mul c
  simp_rw [div_eq_mul_inv]
  rw [integral_add ha hc, setIntegral_const, D.logHaar_real, smul_eq_mul, mul_comm D.len]
  congr 1
  rw [integral_const_mul, D.integral_inv]

private lemma psi_zero_weight_nonpos {f : Flag} (hw : f.w = 0) (hd : f.d ≤ 0) (D : Band) :
    f.psi D = f.d * D.width := by
  change (∫ r in D, Jets.density f r ∂logHaar) = f.d * D.width
  rw [← D.integral_inv, ← integral_const_mul]
  refine setIntegral_congr_fun D.measurableSet fun r hr => ?_
  have hr0 := D.mem_pos hr
  have hc0 : 0 ≤ 2 * f.c / r := div_nonneg (mul_nonneg (by norm_num) f.c_nonneg) hr0.le
  have hd0 : f.d / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd hr0.le
  change min f.w (min (2 * f.c / r - f.w) (f.d / r)) = f.d * r⁻¹
  rw [hw, sub_zero, min_eq_right (hd0.trans hc0), min_eq_right hd0, div_eq_mul_inv]

private lemma exists_affine_strip {p : Nat.Primes} {b : Budget p} {D : Band}
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (he : D.hi * a + c ≤ b.energy) :
    ∃ g : Strip b, g.On D ∧ ∀ r ∈ D, g r = a + c / r := by
  refine Strip.exists_band (fun r => a + c / r) (by fun_prop)
    (fun r hr => add_nonneg ha (div_nonneg hc (D.mem_pos hr).le)) (fun r hr => ?_)
  have hr0 := D.mem_pos hr
  rw [mul_add, mul_div_cancel₀ _ hr0.ne']
  exact (add_le_add (mul_le_mul_of_nonneg_right hr.2.le ha) le_rfl).trans he

private lemma defect_sup_pair {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {I : Sector} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (P₀ P₁ G : BProbe L I Y) :
    (P₀ ⊔ P₁).defect G ≤ P₀.defect G + P₁.defect (P₀ ⊔ G) := by
  have h1 : (P₀ ⊔ P₁) ⊔ G = P₁ ⊔ (P₀ ⊔ G) := by ac_rfl
  simp only [defect, h1]
  linarith

private lemma covers_row {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {b : Budget v.resPrime} {P : Prism v.resPrime K} (T : Frame L P b) {I : Sector}
    {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {α β : ∀ i, Y i →+ T.X i} {G : BProbe L I Y} {A : ℝ}
    (ha : Frame.Covers T α G A) (hb : Frame.Covers T β G A)
    {Q : BProbe L I T.X} (hQ : Q.Ceil A) (hQs : Q.Stable) (r₁ r₂ : P.R) :
    Q.pull (T.C.row α β r₁ r₂) ≤ G := by
  refine (T.C.row_le α β Q r₁ r₂).trans (sup_le ?_ ?_)
  · exact ha _ (hQ.of_le (T.C.star_le hQs r₁))
  · exact hb _ (hQ.of_le (T.C.star_le hQs r₂))

private lemma row_split_three {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] {X Y : ι → Type}
    [∀ i, CommRing (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (C : Coeff u R X) {I : Sector} (α β : ∀ i, Y i →+ X i) (Q : BProbe L I X)
    (a b c d : R) :
    Q.pull (C.row α β a (b + c + d)) ≤
      Q.pull (C.row α β a b) ⊔ Q.pull (C.row α β 0 c) ⊔ Q.pull (C.row α β 0 d) := by
  calc Q.pull (C.row α β a (b + c + d))
      = Q.pull (C.row α β (a + 0) (b + c + d)) := by rw [add_zero]
    _ ≤ Q.pull (C.row α β a (b + c)) ⊔ Q.pull (C.row α β 0 d) := C.row_add α β Q a (b + c) 0 d
    _ ≤ (Q.pull (C.row α β a b) ⊔ Q.pull (C.row α β 0 c)) ⊔ Q.pull (C.row α β 0 d) := by
        refine sup_le_sup_right ?_ _
        have h0 := C.row_add α β Q a b 0 c
        rwa [add_zero] at h0

private lemma row_zero_left {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] {X Y : ι → Type}
    [∀ i, CommRing (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (C : Coeff u R X) {I : Sector} (α β : ∀ i, Y i →+ X i) (Q : BProbe L I X) (y : R) :
    Q.pull (C.row α β 0 y) ≤ (C.star y Q).pull β := by
  refine (C.row_le α β Q 0 y).trans ?_
  rw [Coeff.star_zero, pull_bot, bot_sup_eq]

private lemma row_zero_left_eq {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {R : Type} [CommRing R] {X Y : ι → Type}
    [∀ i, CommRing (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    (C : Coeff u R X) {I : Sector} (α β : ∀ i, Y i →+ X i) (Q : BProbe L I X) (y : R) :
    Q.pull (C.row α β 0 y) = (C.star y Q).pull β := by
  refine le_antisymm (row_zero_left C α β Q y) ?_
  have h : (C.star y Q).pull β = Q.pull (fun i => (C.act y i).comp (β i)) := by
    rw [Coeff.star, pull_pull]
  rw [h]
  refine (pull_congr Q ?_).le
  have hz : ∀ᶠ i in u, C.rep 0 i = 0 := by
    filter_upwards [C.add 0 0] with i hi
    have : C.rep 0 i + C.rep 0 i = C.rep 0 i := by simpa using hi.symm
    have h0 : C.rep 0 i + C.rep 0 i = C.rep 0 i + 0 := by simpa only [add_zero] using this
    exact add_left_cancel h0
  filter_upwards [hz] with i hi z
  simp [Coeff.row_apply, Coeff.act, hi]

/-- Coupled `(m = 0, m = 1)` defect estimate at a zero-weight flag with `-log p ≤ f.d < 0`
or `f.d = 0`. -/
theorem eventually_priced_pair [IsGalois ℚ K]
    (s : Spectral.Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    {A : ℝ} (_hA : (s.flag v).w / 2 ≤ A) (hw0 : (s.flag v).w = 0)
    (hd_case : (-Real.log v.resPrime.val ≤ (s.flag v).d ∧ (s.flag v).d < 0) ∨
      (s.flag v).d = 0)
    (D : Band) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime,
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b)
        {I : Sector} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
        {α β : ∀ i, Y i →+ T.X i} {G : BProbe L I Y},
        T.Covers α G (A + (s.flag v).w / 2) →
        T.Covers β G (A - (s.flag v).w / 2) →
        (T.requests α β I s D 0 U ⊔ T.requests α β I s D 1 U).defect G ≤
          remainder s v A U (tile v.resPrime D 0) +
          remainder s v A U (tile v.resPrime D 1) -
          Module.finrank ℚ K * pairBonusCoeff v.resPrime (s.flag v) * D.width := by
  let p := v.resPrime
  have hp : (1 : ℝ) < p.val := prime_gt p
  have hp0 : (0 : ℝ) < p.val := zero_lt_one.trans hp
  have hA0 : 0 ≤ A := by linarith [hw0]
  have hd_le0 : (s.flag v).d ≤ 0 := by rcases hd_case with ⟨_, h⟩ | h <;> linarith
  have hτ : 0 < threshold p 1 := threshold_pos p 1
  obtain ⟨r, x, nr, hr, wr, hx, hdx, er, ex⟩ := clearing_row s v P
  have hx' : ‖x‖ ≤ 1 := hx.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (s.flag v).c_nonneg))
  obtain ⟨y₀, hy₀_pos, hy₀_lt⟩ := NormedField.exists_norm_lt ℂ_[p]
    (lt_min (Real.exp_pos (s.flag v).d)
      (one_div_pos.mpr (show 0 < 1 + ‖P.D r‖ from by positivity)))
  obtain ⟨hy₀_s, hy₀_r⟩ := le_min_iff.mp hy₀_lt.le
  have hy₀_1 : ‖y₀‖ ≤ 1 := hy₀_r.trans (div_le_self zero_le_one (by simp))
  have hry₀ : ‖y₀ * P.D r‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hy₀_pos.le).trans
      ((le_div_iff₀ (by positivity)).mp hy₀_r)
  let c₀ : Clearing s v P 0 := mkClearing s v P hr nr wr hx hdx er ex hy₀_pos hy₀_1 hy₀_s hry₀ 0
  let c₁ : Clearing s v P 1 := mkClearing s v P hr nr wr hx hdx er ex hy₀_pos hy₀_1 hy₀_s hry₀ 1
  set Z : ℝ := -Real.log ‖y₀‖
  have hZ0 : c₀.Z = Z := rfl
  have hZ1 : c₁.Z = Z := rfl
  have hZ_nn : 0 ≤ Z := neg_nonneg.mpr (Real.log_nonpos hy₀_pos.le hy₀_1)
  have hZd : 0 ≤ Z + (s.flag v).d := c₀.shift
  let δ_act : ℝ := if P.D x = 0 then 0 else max 0 (Real.log ‖P.D x‖)
  have hδ_nn : 0 ≤ δ_act := by dsimp [δ_act]; split_ifs <;> [exact le_rfl; exact le_max_left ..]
  have hδ_le : δ_act ≤ -(s.flag v).d := by
    dsimp [δ_act]
    split_ifs with h0
    · linarith
    · refine max_le (by linarith) ?_
      have h := Real.log_le_log (norm_pos_iff.mpr h0) hdx
      rwa [Real.log_exp] at h
  have hZδ : 0 ≤ Z - δ_act := by linarith
  have hyx_norm : ‖y₀ * P.D x‖ ≤ Real.exp (-(Z - δ_act)) := by
    by_cases h0 : P.D x = 0
    · simp [h0, (Real.exp_pos _).le]
    · have hd1 : ‖P.D x‖ ≤ Real.exp δ_act := by
        rw [← Real.exp_log (norm_pos_iff.mpr h0), Real.exp_le_exp]
        simp [δ_act, h0]
      have ey : ‖y₀‖ = Real.exp (-Z) := by
        rw [show -Z = Real.log ‖y₀‖ from neg_neg _, Real.exp_log hy₀_pos]
      rw [norm_mul, show -(Z - δ_act) = -Z + δ_act by ring, Real.exp_add, ← ey]
      exact mul_le_mul_of_nonneg_left hd1 hy₀_pos.le
  have ht₁_at : P.AtLeast c₀.t₁ (Z - δ_act) := by
    have h := atLeast_of_norm P (P.isTeich_teich 0 (y₀ * P.D x)) 0 (emb v 1) (c := Z - δ_act)
      (by
        rw [P.ev_teich 0 (emb v 1) _ (hyx_norm.trans (Real.exp_le_one_iff.mpr (by linarith)))]
        exact hyx_norm)
    simpa [c₀, mkClearing, factor] using h
  have hs₁_at : P.AtLeast c₁.t₁ ((Z - δ_act) / p.val) := by
    have h := atLeast_of_norm P (P.isTeich_teich 1 (y₀ * P.D x)) 1 (emb v 1) (c := Z - δ_act)
      (by
        rw [P.ev_teich 1 (emb v 1) _ (hyx_norm.trans (Real.exp_le_one_iff.mpr (by linarith)))]
        exact hyx_norm)
    simpa [c₁, mkClearing, factor] using h
  have htx0_at : P.AtLeast (P.teich 0 x) (s.flag v).c := by
    simpa [factor] using atLeast_of_norm P (P.isTeich_teich 0 x) 0 (emb v 1)
      (by rwa [P.ev_teich 0 (emb v 1) x hx'])
  have htx1_at : P.AtLeast (P.teich 1 x) ((s.flag v).c / p.val) := by
    simpa [factor] using atLeast_of_norm P (P.isTeich_teich 1 x) 1 (emb v 1)
      (by rwa [P.ev_teich 1 (emb v 1) x hx'])
  have htx0_w_p : P.AtLeast (P.teich 0 x) ((s.flag v).c / p.val) :=
    ⟨htx0_at.1, fun hn i =>
      (div_le_self (s.flag v).c_nonneg hp.le).trans (htx0_at.2 hn i)⟩
  let τ := threshold p 1
  let e : ℝ := if (s.flag v).d < 0 then min τ δ_act else min τ ((s.flag v).c / p.val)
  have he_nn : 0 ≤ e := by
    dsimp [e]; split_ifs
    · exact le_min hτ.le hδ_nn
    · exact le_min hτ.le (div_nonneg (s.flag v).c_nonneg hp0.le)
  have he_τ : e ≤ τ := by
    dsimp [e]; split_ifs <;> exact min_le_left ..
  obtain ⟨H₀, hdisc₀⟩ := c₀.discount
  obtain ⟨B₀, hB₀, hcont₀⟩ := c₀.contains
  obtain ⟨H₁, hdisc₁⟩ := c₁.discount
  obtain ⟨B₁, hB₁, hcont₁⟩ := c₁.contains
  let Umin : ℝ := max (max (H₀ / D.lo) (H₁ / D.lo))
    (max (A + (Z + e + B₀) / D.lo) (A + (Z / p.val + e + B₁) / D.lo))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (D.hi * A / τ)
  filter_upwards [eventually_ge_atTop Umin] with U hU
  have hU_H0 : H₀ ≤ D.lo * U := (div_le_iff₀' D.pos).mp
    (((le_max_left ..).trans (le_max_left ..)).trans hU)
  have hU_H1 : H₁ ≤ D.lo * U := (div_le_iff₀' D.pos).mp
    (((le_max_right ..).trans (le_max_left ..)).trans hU)
  have hU_B0 : A + (Z + e + B₀) / D.lo ≤ U :=
    ((le_max_left ..).trans (le_max_right ..)).trans hU
  have hU_B1 : A + (Z / p.val + e + B₁) / D.lo ≤ U :=
    ((le_max_right ..).trans (le_max_right ..)).trans hU
  have hU0 : 0 ≤ U := by
    have : 0 ≤ A + (Z + e + B₀) / D.lo :=
      add_nonneg hA0 (div_nonneg (add_nonneg (add_nonneg hZ_nn he_nn) hB₀) D.pos.le)
    linarith
  let Eneed : ℝ := max (D.hi * U + 2 * Z) (max (D.hi * U + 2 * Z / p.val) (D.hi * A + (Z + e)))
  filter_upwards [ample_energy p Eneed, ample_shifts p 1,
    ample_ge p 0 1 (N₀ + 1), ample_rect p D hU0] with b hbE hm₁ hbge hrectU
  have hm₀ : 0 ≤ b.shifts := Nat.zero_le _
  have hbn_low : D.hi * A ≤ ((b.n - 1 : ℕ) : ℝ) * τ := by
    have h1 : N₀ ≤ b.n - 1 := by have := hbge.2.2; omega
    have h2 : D.hi * A < (N₀ : ℝ) * τ := (div_lt_iff₀ hτ).mp hN₀
    have h3 : (N₀ : ℝ) * τ ≤ ((b.n - 1 : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hτ.le
    linarith
  have hEA : D.hi * A + (Z + e) ≤ b.energy :=
    (le_max_right ..).trans ((le_max_right ..).trans hbE)
  obtain ⟨g₀, og₀, vg₀⟩ := exists_affine_strip (b := b) (D := D) (a := U) (c := 2 * Z)
    hU0 (by positivity) ((le_max_left ..).trans hbE)
  obtain ⟨h₁₀, oh₁₀, vh₁₀⟩ := exists_affine_strip (b := b) (D := D) (a := A) (c := Z)
    hA0 hZ_nn (by linarith)
  obtain ⟨h₂₀, oh₂₀, vh₂₀⟩ := exists_affine_strip (b := b) (D := D) (a := A) (c := Z - δ_act)
    hA0 hZδ (by linarith)
  obtain ⟨fA, ofA, vfA⟩ := exists_affine_strip (b := b) (D := D) (a := A) (c := 0)
    hA0 le_rfl (by linarith)
  obtain ⟨f₁, of₁, vf₁⟩ := exists_affine_strip (b := b) (D := D) (a := A) (c := e)
    hA0 he_nn (by linarith)
  obtain ⟨q₀, oq₀, vq₀⟩ := exists_affine_strip (b := b) (D := D) (a := A) (c := Z + e)
    hA0 (add_nonneg hZ_nn he_nn) hEA
  obtain ⟨qβ, oqβ, vqβ⟩ := exists_affine_strip (b := b) (D := D) (a := A) (c := Z - δ_act + e)
    hA0 (add_nonneg hZδ he_nn) (by linarith)
  obtain ⟨g₁, og₁, vg₁⟩ := exists_affine_strip (b := b) (D := D) (a := U) (c := 2 * Z / p.val)
    hU0 (by positivity) ((le_max_left ..).trans ((le_max_right ..).trans hbE))
  obtain ⟨h₁₁, oh₁₁, vh₁₁⟩ := exists_affine_strip (b := b) (D := D) (a := A) (c := Z / p.val + e)
    hA0 (by positivity) (by have hzp : Z / p.val ≤ Z := div_le_self hZ_nn hp.le; linarith)
  obtain ⟨h₂₁, oh₂₁, vh₂₁⟩ := exists_affine_strip (b := b) (D := D) (a := A) (c := Z / p.val)
    hA0 (by positivity) (by have hzp : Z / p.val ≤ Z := div_le_self hZ_nn hp.le; linarith)
  intro ι u L T I Y _ _ α β G ha' hb'
  have ha : T.Covers α G A := by simpa [hw0] using ha'
  have hb : T.Covers β G A := by simpa [hw0] using hb'
  set P₀ := T.requests α β I s D 0 U
  set P₁ := T.requests α β I s D 1 U
  set H := P₀ ⊔ G
  have hP₀_le : P₀ ≤ (T.envelope c₀ I g₀ : BProbe L I T.X).pull
      (T.common α β c₀ : ∀ i, Y i →+ T.X i) := by
    apply Finset.sup_le; intro τ' _
    let j := branch v 0 τ'
    have hne : c₀.z ^ 2 ≠ 0 := by
      intro h0
      have := congrArg (P.ev j) h0
      rw [map_pow, map_zero] at this
      exact pow_ne_zero _ (P.teich_ne c₀.teich c₀.ne _) this
    have ht : T.jet I j 2 (Strip.rect b D U) ≤ T.C.star (c₀.z ^ 2) (T.jet I j 2 g₀) := by
      rw [T.jet_teich I _ _ (P.teich_pow c₀.teich _) hne, Prism.w_pow, c₀.w, hZ0, factor,
        pow_zero, div_one, Nat.cast_ofNat]
      refine T.jet_mono I _ _ (hrectU.onBand.le_tilt (by positivity) fun r hr => ?_)
      rw [hrectU.of_mem hr, vg₀ r hr]; linarith
    refine le_trans (pull_mono _ ht) (le_trans ?_ (pull_mono _ (T.le_envelope c₀ I g₀ (emb v τ'))))
    rw [Frame.common, Coeff.row_star, Coeff.row_star]
    exact T.C.row_mod α β _ (T.kill_jet I (s := j) hm₀ le_rfl _) (c₀.alpha τ') (c₀.beta τ')
  have hP₀_short : (T.block I 0 1 h₁₀ ⊔ T.block I 0 2 h₂₀).pull (T.common α β c₀) ≤ G := by
    rw [pull_sup]
    have ht0_at : P.AtLeast c₀.t₀ Z := ⟨c₀.value.1, fun hn i => by
      have := c₀.value.2 hn i
      rw [hZ0, factor, pow_zero, div_one] at this
      linarith [(s.flag v).c_nonneg]⟩
    have hz0_at : P.AtLeast c₀.z Z := ⟨c₀.teich, fun _ i => by rw [c₀.w, hZ0, factor, pow_zero, div_one]⟩
    refine sup_le ?_ ?_
    · refine le_trans (T.C.row_le α β (T.block I 0 1 h₁₀) _ _) (sup_le ?_ ?_)
      · refine ha _ ((T.ceil_block I 0 1 ?_).of_le (T.tilt_block I 0 1 h₁₀ hz0_at))
        exact oh₁₀.ceil_tilt hZ_nn hA0 fun r hr => by rw [vh₁₀ r hr]
      · refine le_trans (pull_mono _ (T.C.star_add _ _ (T.block I 0 1 h₁₀))) ?_
        rw [pull_sup, Coeff.star_mul, T.kill_first I hm₀, Coeff.star_bot, pull_bot, sup_bot_eq]
        refine hb _ ((T.ceil_block I 0 1 ?_).of_le (T.tilt_block I 0 1 h₁₀ ht0_at))
        exact oh₁₀.ceil_tilt hZ_nn hA0 fun r hr => by rw [vh₁₀ r hr]
    · refine le_trans (T.C.row_le α β (T.block I 0 2 h₂₀) _ _) (sup_le ?_ ?_)
      · refine ha _ ((T.ceil_block I 0 2 ?_).of_le (T.tilt_block I 0 2 h₂₀ hz0_at))
        refine oh₂₀.ceil_tilt hZ_nn hA0 fun r hr => ?_
        rw [vh₂₀ r hr]
        have := D.mem_pos hr; gcongr; linarith
      · refine le_trans (pull_mono _ (T.C.star_add _ _ (T.block I 0 2 h₂₀))) ?_
        rw [pull_sup, Coeff.star_mul, T.cancel_block]
        refine sup_le ?_ ?_
        · refine hb _ ((T.ceil_block I 0 2 ?_).of_le (T.tilt_block I 0 2 h₂₀ ht0_at))
          refine oh₂₀.ceil_tilt hZ_nn hA0 fun r hr => ?_
          rw [vh₂₀ r hr]
          have := D.mem_pos hr; gcongr; linarith
        · refine hb _ ((T.ceil_block I 0 1 ?_).of_le (T.tilt_block I 0 1 h₂₀ ht₁_at))
          exact oh₂₀.ceil_tilt hZδ hA0 fun r hr => by rw [vh₂₀ r hr]
  have hh20_le : h₂₀ ≤ h₁₀ := oh₂₀.le fun r hr => by
    rw [vh₂₀ r hr, vh₁₀ r hr]; have := D.mem_pos hr; gcongr; linarith
  have hh10_le_g0 : h₁₀ ≤ g₀.tilt B₀ := oh₁₀.le_tilt hB₀ fun r hr => by
    rw [vh₁₀ r hr, vg₀ r hr]
    have hr0 := D.mem_pos hr
    have hbnd : B₀ / r ≤ B₀ / D.lo := div_le_div_of_nonneg_left hB₀ D.pos hr.1
    have hzp : Z / r ≤ 2 * Z / r := by gcongr; linarith
    have he1 : 0 ≤ (Z + e) / D.lo := div_nonneg (add_nonneg hZ_nn he_nn) D.pos.le
    rw [add_div] at hU_B0
    linarith
  have hdef₀ : P₀.defect G ≤
      (Module.finrank ℚ K : ℝ) * (2 * (U - A) * D.len + δ_act * D.width - 2 * s.δ v * D.width) +
        2 * Real.log (v.abv (discr K)) * D.width := by
    refine (defect_mono hP₀_le hP₀_short).trans ((defect_pull_le ..).trans ?_)
    have hsup_le : T.block I 0 1 h₁₀ ⊔ T.block I 0 2 h₂₀ ≤ T.envelope c₀ I g₀ :=
      le_trans (sup_le (le_trans (T.block_one_le_two I 0 h₁₀) (T.block_mono I 0 2 hh10_le_g0))
        (T.block_mono I 0 2 (le_trans hh20_le hh10_le_g0))) (hcont₀ hm₀ T I g₀)
    rw [defect_of_ge hsup_le, T.cap_blocks I hm₀ hh20_le]
    have hgh : g₀.High D H₀ := ⟨og₀, fun r hr => by
      rw [vg₀ r hr]
      have hr0 := D.mem_pos hr
      have : U ≤ U + 2 * Z / r := le_add_of_nonneg_right (by positivity)
      exact hU_H0.trans (mul_le_mul hr.1 this hU0 hr0.le)⟩
    have hd0 := hdisc₀ hm₀ T I hgh
    rw [hZ0, factor, pow_zero, div_one, div_one] at hd0
    have hag0 := area_const_add_inv og₀ vg₀
    have hah1 := area_const_add_inv oh₁₀ vh₁₀
    have hah2 := area_const_add_inv oh₂₀ vh₂₀
    linear_combination hd0 + (Module.finrank ℚ K : ℝ) * (2 * hag0 - hah1 - hah2)
  have hq0_le : q₀ ≤ (Strip.rect b D U).tilt B₀ := oq₀.le_tilt hB₀ fun r hr => by
    rw [vq₀ r hr, hrectU.of_mem hr]
    have : (Z + e) / r + B₀ / r ≤ (Z + e + B₀) / D.lo := by
      rw [← add_div]; exact div_le_div_of_nonneg_left (by positivity) D.pos hr.1
    linarith
  have hq0_pull : (T.block I 0 2 q₀).pull (T.common α β c₀) ≤ H :=
    (pull_mono _ (T.block_mono I 0 2 hq0_le)).trans
      ((requests_ge_block T α β hm₀ c₀ le_rfl (hcont₀ hm₀ T I _)).trans le_sup_left)
  have hqβ_le : qβ ≤ q₀ := oqβ.le fun r hr => by
    rw [vqβ r hr, vq₀ r hr]; have := D.mem_pos hr; gcongr; linarith
  have hqβ_pull : (T.block I 0 2 qβ).pull (T.common α β c₀) ≤ H :=
    (pull_mono _ (T.block_mono I 0 2 hqβ_le)).trans hq0_pull
  let y₁ := T.C.row α β 1 (P.teich 0 x)
  have hf1_eq_q0 : q₀.tilt Z = f₁ := by
    refine Strip.ext_pos fun r hr => ?_
    by_cases hD : r ∈ D
    · rw [Strip.tilt_apply q₀ hZ_nn hr, vq₀ r hD, vf₁ r hD]
      rw [show A + (Z + e) / r - Z / r = A + e / r by ring]
      exact max_eq_right (add_nonneg hA0 (div_nonneg he_nn hr.le))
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
      · exact ⟨-c₀.t₁, by simp [c₀, mkClearing]⟩
    exact le_trans hmod (le_trans (pull_mono _ (T.block_one_le_two I 0 q₀)) hq0_pull)
  have hfA_le_f1 : fA ≤ f₁ := ofA.le fun r hr => by
    rw [vfA r hr, vf₁ r hr, zero_div, add_zero]
    exact le_add_of_nonneg_right (div_nonneg he_nn (D.mem_pos hr).le)
  have hf1_tilt_fA : f₁.tilt τ ≤ fA := of₁.tilt_le hτ.le fun r hr => by
    rw [vf₁ r hr, vfA r hr, zero_div, add_zero]; have := D.mem_pos hr; gcongr
  have hfA_ceil : fA.Ceil A := ofA.ceil' hA0 fun r hr => by rw [vfA r hr, zero_div, add_zero]
  have hfA_low : fA.Low (((b.n - 1 : ℕ) : ℝ) * τ) := (ofA.low hfA_ceil).mono hbn_low
  have hstep : T.block I 1 1 f₁ ≤ T.block I 0 1 f₁ ⊔ T.F I fA :=
    block_one_step T I hm₀ hm₁ hfA_le_f1 hf1_tilt_fA hfA_low
  have hy1_1 : (T.block I 1 1 f₁).pull y₁ ≤ H := by
    refine (pull_mono _ hstep).trans ?_
    rw [pull_sup]
    exact sup_le hy1_0 ((covers_row T ha hb (T.ceil_F I fA hfA_ceil) (T.stable_F I fA) _ _).trans
      le_sup_right)
  have hβ_1_of_neg (hdn : (s.flag v).d < 0) : (T.block I 1 1 f₁).pull β ≤ H := by
    have he_eq : e = min τ δ_act := by dsimp [e]; simp only [hdn, ↓reduceIte]
    by_cases hδ0 : δ_act = 0
    · have he0 : e = 0 := by rw [he_eq, hδ0, min_eq_right hτ.le]
      have hf1c : f₁.Ceil A := of₁.ceil' hA0 fun r hr => by rw [vf₁ r hr, he0, zero_div, add_zero]
      exact (hb _ (T.ceil_block I 1 1 hf1c)).trans le_sup_right
    · have hDx_ne : P.D x ≠ 0 := fun h0 => hδ0 (by simp [δ_act, h0])
      have hδ_pos : 0 < δ_act := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
      have hδ_log : δ_act = Real.log ‖P.D x‖ := by
        simp only [δ_act, hDx_ne, ↓reduceIte] at hδ_pos ⊢
        exact max_eq_right ((lt_max_iff.mp hδ_pos).resolve_left (lt_irrefl 0)).le
      have hyx_ne : y₀ * P.D x ≠ 0 := mul_ne_zero (norm_pos_iff.mp hy₀_pos) hDx_ne
      have ht1_ev : P.ev (0, emb v 1) c₀.t₁ = y₀ * P.D x :=
        P.ev_teich 0 (emb v 1) _ (hyx_norm.trans (Real.exp_le_one_iff.mpr (by linarith)))
      have ht1_ne : c₀.t₁ ≠ 0 := fun h0 => hyx_ne (by rw [← ht1_ev, h0, map_zero])
      have ht1_w : P.w (branch v 0 1) c₀.t₁ = Z - δ_act := by
        rw [branch, Prism.w, ht1_ev, norm_mul,
          Real.log_mul hy₀_pos.ne' (norm_pos_iff.mpr hDx_ne).ne', hδ_log, pow_zero, div_one]
        dsimp [Z]; ring
      have hqβ_tilt : qβ.tilt (Z - δ_act) = f₁ := by
        refine Strip.ext_pos fun r hr => ?_
        by_cases hD : r ∈ D
        · rw [Strip.tilt_apply qβ hZδ hr, vqβ r hD, vf₁ r hD]
          rw [show A + (Z - δ_act + e) / r - (Z - δ_act) / r = A + e / r by ring]
          exact max_eq_right (add_nonneg hA0 (div_nonneg he_nn hr.le))
        · rw [Strip.tilt_apply qβ hZδ hr, oqβ hD, of₁ hD]
          simp [div_nonneg hZδ hr.le]
      have hβ_0 : (T.block I 0 1 f₁).pull β ≤ H := by
        have hst : T.C.star (P.xi 0 * c₀.t₁) (T.block I 0 2 qβ) = T.block I 0 1 f₁ := by
          rw [Coeff.star_mul, T.cancel_block,
            T.block_teich I 0 1 (branch v 0 1) c₀.deriv.1 ht1_ne, ht1_w, hqβ_tilt]
        rw [← hst, ← row_zero_left_eq T.C α β]
        have hsplit : (T.block I 0 2 qβ).pull (T.C.row α β 0 (P.xi 0 * c₀.t₁)) =
            (T.block I 0 2 qβ).pull
              (T.C.row α β (c₀.z + -c₀.z) ((c₀.t₀ + P.xi 0 * c₀.t₁) + -c₀.t₀)) := by
          simp
        rw [hsplit]
        refine le_trans (T.C.row_add α β (T.block I 0 2 qβ) _ _ _ _) (sup_le hqβ_pull ?_)
        have hrow : (T.block I 0 2 qβ).pull (T.C.row α β (-c₀.z) (-c₀.t₀)) =
            (T.C.star (-c₀.z) (T.block I 0 2 qβ)).pull y₁ := by
          rw [Coeff.row_star]
          congr 1; simp [c₀, mkClearing]
        rw [hrow]
        have hstz : T.C.star (-c₀.z) (T.block I 0 2 qβ) ≤ T.block I 0 2 (qβ.tilt Z) :=
          (T.C.star_anti (T.stable_block I 0 2 qβ) (dvd_neg.mpr dvd_rfl)).trans
            (T.tilt_block I 0 2 qβ ⟨c₀.teich, fun _ i => by rw [c₀.w, hZ0, factor, pow_zero, div_one]⟩)
        have hceil : (qβ.tilt Z).Ceil A := oqβ.ceil_tilt hZ_nn hA0 fun r hr => by
          rw [vqβ r hr]
          have heδ : e ≤ δ_act := by rw [he_eq]; exact min_le_right ..
          have := D.mem_pos hr
          rw [show A + (Z - δ_act + e) / r = A + Z / r + (e - δ_act) / r by ring]
          linarith [div_nonpos_of_nonpos_of_nonneg (show e - δ_act ≤ 0 by linarith) this.le]
        exact (covers_row T ha hb ((T.ceil_block I 0 2 hceil).of_le hstz)
          (T.C.stable_star (T.stable_block I 0 2 qβ) _) _ _).trans le_sup_right
      refine (pull_mono _ hstep).trans ?_
      rw [pull_sup]
      exact sup_le hβ_0 ((hb _ (T.ceil_F I fA hfA_ceil)).trans le_sup_right)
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
    rw [vh₁₁ r hr, vf₁ r hr, add_div]; linarith
  have hh21_tilt : h₂₁.tilt (Z / p.val) ≤ fA := oh₂₁.tilt_le (by positivity) fun r hr => by
    rw [vh₂₁ r hr, vfA r hr, zero_div, add_zero]
  have hP₁_short : (T.block I 1 1 h₁₁ ⊔ T.block I 1 2 h₂₁).pull (T.common α β c₁) ≤ H := by
    have hcom_eq : T.common α β c₁ =
        T.C.row α β c₁.z (c₁.z * P.teich 0 x + c₁.z * (P.teich 1 x - P.teich 0 x) + P.xi 1 * c₁.t₁) := by
      unfold Frame.common
      congr 1
      have ht01 : c₁.t₀ = c₁.z * P.teich 1 x := rfl
      rw [ht01]; ring
    rw [pull_sup, hcom_eq]
    refine sup_le ?_ ?_
    · refine le_trans (row_split_three T.C α β (T.block I 1 1 h₁₁) _ _ _ _) (sup_le (sup_le ?_ ?_) ?_)
      · have h1 : (T.block I 1 1 h₁₁).pull (T.C.row α β c₁.z (c₁.z * P.teich 0 x)) =
            (T.C.star c₁.z (T.block I 1 1 h₁₁)).pull y₁ := by
          rw [Coeff.row_star]; congr 1; simp
        rw [h1]
        exact (pull_mono _ ((T.tilt_block I 1 1 h₁₁ hz1_at).trans (T.block_mono I 1 1 hh11_tilt))).trans hy1_1
      · refine le_trans (row_zero_left T.C α β (T.block I 1 1 h₁₁) _) ?_
        rw [Coeff.star_mul]
        have hst : T.C.star c₁.z (T.block I 1 1 h₁₁) ≤ T.block I 1 1 f₁ :=
          (T.tilt_block I 1 1 h₁₁ hz1_at).trans (T.block_mono I 1 1 hh11_tilt)
        refine (pull_mono _ (T.C.star_mono _ hst)).trans ?_
        by_cases hdn : (s.flag v).d < 0
        · exact (pull_mono _ (T.C.star_le (T.stable_block I 1 1 f₁) _)).trans (hβ_1_of_neg hdn)
        · have he_c : e ≤ (s.flag v).c / p.val := by
            dsimp [e]; simp only [hdn, ↓reduceIte]; exact min_le_right ..
          have hsub : P.teich 1 x - P.teich 0 x = P.teich 1 x + -(P.teich 0 x) := sub_eq_add_neg ..
          rw [hsub]
          refine le_trans (pull_mono _ (T.C.star_add _ _ (T.block I 1 1 f₁))) ?_
          rw [pull_sup]
          have hcf : (f₁.tilt ((s.flag v).c / p.val)).Ceil A :=
            of₁.ceil_tilt (div_nonneg (s.flag v).c_nonneg hp0.le) hA0 fun r hr => by
              rw [vf₁ r hr]; have := D.mem_pos hr; gcongr
          refine sup_le ?_ ?_
          · exact (hb _ ((T.ceil_block I 1 1 hcf).of_le (T.tilt_block I 1 1 f₁ htx1_at))).trans le_sup_right
          · exact (hb _ ((T.ceil_block I 1 1 hcf).of_le
              ((T.C.star_anti (T.stable_block I 1 1 f₁) (dvd_neg.mpr dvd_rfl)).trans
                (T.tilt_block I 1 1 f₁ htx0_w_p)))).trans le_sup_right
      · refine le_trans (row_zero_left T.C α β (T.block I 1 1 h₁₁) _) ?_
        rw [Coeff.star_mul, T.kill_first I hm₁, Coeff.star_bot, pull_bot]
        exact bot_le
    · refine le_trans (row_split_three T.C α β (T.block I 1 2 h₂₁) _ _ _ _) (sup_le (sup_le ?_ ?_) ?_)
      · have h1 : (T.block I 1 2 h₂₁).pull (T.C.row α β c₁.z (c₁.z * P.teich 0 x)) =
            (T.C.star c₁.z (T.block I 1 2 h₂₁)).pull y₁ := by
          rw [Coeff.row_star]; congr 1; simp
        rw [h1]
        have hst : T.C.star c₁.z (T.block I 1 2 h₂₁) ≤ T.block I 1 2 fA :=
          (T.tilt_block I 1 2 h₂₁ hz1_at).trans (T.block_mono I 1 2 hh21_tilt)
        exact (covers_row T ha hb ((T.ceil_block I 1 2 hfA_ceil).of_le hst)
          (T.C.stable_star (T.stable_block I 1 2 h₂₁) _) _ _).trans le_sup_right
      · refine le_trans (row_zero_left T.C α β (T.block I 1 2 h₂₁) _) ?_
        rw [Coeff.star_mul]
        have hst : T.C.star c₁.z (T.block I 1 2 h₂₁) ≤ T.block I 1 2 fA :=
          (T.tilt_block I 1 2 h₂₁ hz1_at).trans (T.block_mono I 1 2 hh21_tilt)
        refine (hb _ ?_).trans le_sup_right
        exact (T.ceil_block I 1 2 hfA_ceil).of_le
          ((T.C.star_mono _ hst).trans (T.C.star_le (T.stable_block I 1 2 fA) _))
      · refine le_trans (row_zero_left T.C α β (T.block I 1 2 h₂₁) _) ?_
        rw [Coeff.star_mul, T.cancel_block]
        rcases hd_case with ⟨hd_lo, hdn⟩ | hd0
        · have hδp_e : δ_act / p.val ≤ e := by
            dsimp [e]; simp only [hdn, ↓reduceIte]
            refine le_min ?_ (div_le_self hδ_nn hp.le)
            unfold τ threshold
            rw [pow_one]
            gcongr; linarith
          have ht : h₂₁.tilt ((Z - δ_act) / p.val) ≤ f₁ :=
            oh₂₁.tilt_le (by positivity) fun r hr => by
              rw [vh₂₁ r hr, vf₁ r hr]
              have hr0 := D.mem_pos hr
              rw [show A + (Z / p.val) / r = A + (δ_act / p.val) / r + ((Z - δ_act) / p.val) / r by ring]
              have : (δ_act / p.val) / r ≤ e / r := div_le_div_of_nonneg_right hδp_e hr0.le
              linarith
          exact (pull_mono _ ((T.tilt_block I 1 1 h₂₁ hs₁_at).trans (T.block_mono I 1 1 ht))).trans
            (hβ_1_of_neg hdn)
        · have hδ0 : δ_act = 0 := le_antisymm (by linarith) hδ_nn
          have ht : (h₂₁.tilt ((Z - δ_act) / p.val)).Ceil A := by
            rw [hδ0, sub_zero]; exact hfA_ceil.of_le hh21_tilt
          exact (hb _ ((T.ceil_block I 1 1 ht).of_le (T.tilt_block I 1 1 h₂₁ hs₁_at))).trans le_sup_right
  have hh21_le : h₂₁ ≤ h₁₁ := oh₂₁.le fun r hr => by
    rw [vh₂₁ r hr, vh₁₁ r hr, add_div]; have := D.mem_pos hr
    linarith [div_nonneg he_nn this.le]
  have hh11_le_g1 : h₁₁ ≤ g₁.tilt B₁ := oh₁₁.le_tilt hB₁ fun r hr => by
    rw [vh₁₁ r hr, vg₁ r hr]
    have hr0 := D.mem_pos hr
    have hbnd : (Z / p.val + e + B₁) / r ≤ (Z / p.val + e + B₁) / D.lo :=
      div_le_div_of_nonneg_left (by positivity) D.pos hr.1
    rw [show A + (Z / p.val + e) / r = A + (Z / p.val + e + B₁) / r - B₁ / r by ring]
    have : 0 ≤ (2 * Z / p.val) / r := by positivity
    linarith
  have hdef₁ : P₁.defect H ≤
      (Module.finrank ℚ K : ℝ) * (2 * (U - A) * D.len - e * D.width -
          2 * s.δ v * (D.width / p.val)) +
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
      exact hU_H1.trans (mul_le_mul hr.1 this hU0 hr0.le)⟩
    have hd1 := hdisc₁ hm₁ T I hgh
    rw [hZ1, factor, pow_one] at hd1
    have hag1 := area_const_add_inv og₁ vg₁
    have hah1 := area_const_add_inv oh₁₁ vh₁₁
    have hah2 := area_const_add_inv oh₂₁ vh₂₁
    dsimp only [p] at hag1 hah1 hah2 ⊢
    linear_combination hd1 + (Module.finrank ℚ K : ℝ) * (2 * hag1 - hah1 - hah2)
  refine (defect_sup_pair P₀ P₁ G).trans ((add_le_add hdef₀ hdef₁).trans ?_)
  have hpsi0 := psi_zero_weight_nonpos hw0 hd_le0 (tile p D 0)
  have hpsi1 := psi_zero_weight_nonpos hw0 hd_le0 (tile p D 1)
  simp only [remainder, tile, factor, pow_zero, pow_one, Band.len_scale, Band.width_scale,
    div_one] at hpsi0 hpsi1 ⊢
  rw [hpsi0, hpsi1]
  have hgap : δ_act - e ≤ -(s.flag v).d - (s.flag v).d / p.val - pairBonusCoeff p (s.flag v) := by
    dsimp only [pairBonusCoeff, p, τ, e]
    rcases hd_case with ⟨hd_lo, hdn⟩ | hd0
    · simp only [hw0, hd_lo, hdn, and_self, ↓reduceIte]
      have h1 : δ_act - min (threshold v.resPrime 1) δ_act = max 0 (δ_act - threshold v.resPrime 1) := by
        rcases le_total (threshold v.resPrime 1) δ_act with h | h
        · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
        · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_self]
      rw [h1]
      have h2 : max 0 (δ_act - threshold v.resPrime 1) ≤ max 0 (-(s.flag v).d - threshold v.resPrime 1) :=
        max_le_max_left 0 (sub_le_sub_right hδ_le _)
      linear_combination h2
    · simp only [hw0, hd0, lt_self_iff_false, and_false, ↓reduceIte]
      have hδ0 : δ_act = 0 := le_antisymm (by linarith only [hδ_le, hd0]) hδ_nn
      rw [hδ0]
      exact le_of_eq (by ring)
  have hrk : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hDw : 0 ≤ D.width := D.width_pos.le
  have hmul : (Module.finrank ℚ K : ℝ) * (δ_act - e) * D.width ≤
      (Module.finrank ℚ K : ℝ) * (-(s.flag v).d - (s.flag v).d / p.val -
        pairBonusCoeff p (s.flag v)) * D.width :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hrk) hDw
  dsimp only [p] at hmul ⊢
  linear_combination hmul

end CoupledClearing

/-! ### Main upgraded `flagOverlap` theorem -/

private theorem defect_finset_sum {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {I : Sector} {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {α : Type} (d : Finset α) (f : α → BProbe L I X) (Q : BProbe L I X) :
    (d.sup f).defect Q ≤ ∑ i ∈ d, (f i).defect Q :=
  (defect_mono le_rfl (Finset.sup_le (f := fun _ => Q) (fun _ _ => le_rfl))).trans
    (defect_finset_sup d f (fun _ => Q))

private theorem build_bonus {K : Type} [Field K] [NumberField K]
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
    have hsc := (BProbe.scale_le L.U c.J).mpr hc
    refine le_trans ?_ hsc
    rw [BProbe.scale_apply, Asymptotic.const_le]
    unfold FlagOverlap.gain
    exact le_of_eq (by ring)
  · intro W x hx hf
    exact (via hx).mpr (FlagOverlap.by_marker h hd hu hs hx hf)
  · intro W x hx hc ha hb
    exact (via hx).mpr (FlagOverlap.by_taps hd hu hA hx hc ha hb)

/-- Unconditional upgraded `flagOverlap` with `pairBonus s.band v.resPrime (s.flag v)`. -/
theorem flagOverlap_pair {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
    (s : Spectral.Input K) (v : FinPlace K) (A : ℝ) (hA : (s.flag v).w / 2 ≤ A) :
    ∃ loss : ℝ, 0 ≤ loss ∧
    (∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.LeafPack hk s I t loss)) ∧
    (∀ᶠ U in atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
        (N : ℕ) [NeZero N] (_ : q ∣ N) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
        Nonempty (FlagOverlapBonus L hk s c d A U loss
          (pairBonus s.band v.resPrime (s.flag v)) N)) := by
  have hlow : Jets.Lower K := Jets.lower K (Jets.prisms K)
  let p := v.resPrime
  by_cases hcond : (p.val : ℝ) * s.band.lo < s.band.hi ∧
      s.band.hi ≤ (p.val : ℝ) ^ 2 * s.band.lo ∧ (s.flag v).w = 0 ∧
      ((-Real.log p.val ≤ (s.flag v).d ∧ (s.flag v).d < 0) ∨ (s.flag v).d = 0)
  · rcases hcond with ⟨hlo, hhi, hw0, hd_case⟩
    obtain ⟨P, hp⟩ := hlow v
    obtain ⟨F, hDp_mem, hDp_sh, hother_sh⟩ := pairFold_exists p s.band hlo hhi
    set Dp := pairBand p s.band hlo
    have hbon_eq : pairBonus s.band p (s.flag v) = pairBonusCoeff p (s.flag v) * Dp.width := by
      simp [pairBonus, hlo, hhi, pairBand_width p s.band hlo, Dp]
    refine ⟨F.loss P, F.loss_nonneg P, eventually_leaf hp F, ?_⟩
    have hother : ∀ᶠ U in atTop, ∀ᶠ b in ample p,
        ∀ D ∈ F.parts, D ≠ Dp → Priced s v P b A U D 0 := by
      apply double_finset; intro D _
      by_cases hD : D = Dp
      · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ hne => (hne hD).elim
      · exact (eventually_priced s v P hA D 0).mono fun _ hb => hb.mono fun _ hp0 _ => hp0
    have hpair := eventually_priced_pair s v P hA hw0 hd_case Dp
    filter_upwards [eventually_ge_atTop 0, hpair, hother,
      F.eventually_active P 2 1 one_pos] with U hu hp2 ho hact
    obtain ⟨e, he⟩ := exists_nat_gt (s.band.hi * U / Real.log p.val)
    rw [div_lt_iff₀ (log_prime_pos _)] at he
    refine ⟨p.val ^ (e * 2), pow_pos p.prop.pos _, ?_⟩
    intro κ L hk N _ dvd c d hd
    obtain ⟨b, hp2', ho', hact', hsize, _, _, hbig⟩ :=
      (hp2.and (ho.and (hact.and ((FlagOverlap.eventually_sized F hd hu).and
        (ample_ge p 0 0 (e * 2)))))).exists
    simp only [Band.scale_one] at hact'
    obtain ⟨T, hr⟩ := hp L hk b
    refine build_bonus ⟨hk, hr⟩ hA hu hd hsize he.le hbig dvd ?_
    have hdef : (FlagOverlap.marker T F c.J U).defect (FlagOverlap.taps A U) ≤
        remainder s v A U s.band - Module.finrank ℚ K * pairBonus s.band p (s.flag v) := by
      rw [← sum_remainder s v F, hbon_eq]
      have hterm : ∀ D ∈ F.parts,
          ((F.shifts D).sup fun m => Finset.univ.sup (FlagOverlap.want (s := s) T c.J U D m)).defect
            (FlagOverlap.taps A U) ≤
          (∑ m ∈ F.shifts D, remainder s v A U (tile p D m)) -
            if D = Dp then Module.finrank ℚ K * pairBonusCoeff p (s.flag v) * Dp.width else 0 := by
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
          rw [hDp_sh]; simp only [↓reduceIte]
          have h01 : ({0, 1} : Finset ℕ).sup (fun m =>
              Finset.univ.sup (FlagOverlap.want (s := s) T c.J U Dp m)) ≤
              FlagOverlap.taps A U ⊔
                (T.requests (FlagOverlap.lit T (FlagOverlap.alpha s b))
                  (FlagOverlap.lit T (FlagOverlap.beta s b)) c.J s Dp 0 U ⊔
                 T.requests (FlagOverlap.lit T (FlagOverlap.alpha s b))
                  (FlagOverlap.lit T (FlagOverlap.beta s b)) c.J s Dp 1 U) := by
            simp only [Finset.sup_insert, Finset.sup_singleton]
            refine sup_le
              ((FlagOverlap.supply_slot T (A := A) hu Dp 0).trans
                (sup_le_sup_left le_sup_left _))
              ((FlagOverlap.supply_slot T (A := A) hu Dp 1).trans
                (sup_le_sup_left le_sup_right _))
          refine (defect_mono h01 le_rfl).trans ?_
          rw [sup_comm, defect, sup_right_idem, ← defect]
          have hs01 : ∑ m ∈ ({0, 1} : Finset ℕ), remainder s v A U (tile p Dp m) =
              remainder s v A U (tile p Dp 0) + remainder s v A U (tile p Dp 1) := by
            simp
          rw [hs01]
          exact hp2' T hcovA hcovB
        · rw [hother_sh D hD hDeq, ite_eq_right_iff.mpr (fun h => (hDeq h).elim), sub_zero, Finset.sup_singleton,
            Finset.sum_singleton]
          refine (defect_mono (FlagOverlap.supply_slot T (A := A) hu D 0) le_rfl).trans ?_
          rw [sup_comm, defect, sup_right_idem, ← defect]
          exact ho' D hD hDeq T hcovA hcovB
      refine (defect_finset_sum F.parts _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' F.parts Dp]; simp only [hDp_mem, ↓reduceIte]
      exact le_of_eq (by ring)
    rw [defect_inf, FlagOverlap.cap_marker, T.cap_mark hact' c.J (by decide) le_rfl,
      remainder, Nat.cast_ofNat] at hdef
    rw [FlagOverlap.gain, FlagOverlap.meet]
    linear_combination hdef
  · have hbon0 : pairBonus s.band p (s.flag v) = 0 := by
      unfold pairBonus pairBonusCoeff
      dsimp only
      split_ifs with h1 h2 h3 h4
      · exact (hcond ⟨h1.1, h1.2, h2, Or.inl h3⟩).elim
      · exact (hcond ⟨h1.1, h1.2, h2, Or.inr h4⟩).elim
      · ring
      · ring
      · rfl
    obtain ⟨loss, hl, hleaf, hov⟩ := Jets.flagOverlap hlow s v A hA
    refine ⟨loss, hl, hleaf, hov.mono fun U hU => ?_⟩
    obtain ⟨q, hq, hf⟩ := hU
    exact ⟨q, hq, fun L hk N _ dvd c d hd => by
      rw [hbon0]
      exact ⟨FlagOverlapBonus.ofZero (hf L hk N dvd c d hd).some⟩⟩

end JSP000780.PairOverlap
