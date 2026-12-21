module
public import Erdos939.PosWeightPairOverlap
public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Beal.SpectralBound.Setup
public import OAI.NumberTheory.Beal.SpectralBound.Comparison
public import OAI.NumberTheory.Beal.SpectralBound.Discriminant
public import OAI.NumberTheory.Beal.SpectralBound.Evaluation
public import OAI.NumberTheory.Beal.SpectralBound.CostBounds
public import OAI.NumberTheory.Beal.SpectralBound.Reserve
public import OAI.NumberTheory.Beal.SpectralBound.Exchange
public import OAI.NumberTheory.Beal.SpectralBound.Markers
public import OAI.NumberTheory.Beal.SpectralBound.TotalCost
public import OAI.NumberTheory.Beal.SpectralBound.WarmComparisons
public import OAI.NumberTheory.Beal.SpectralBound.GlobalEstimate
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.NeutralSubstitution.Rule
public import OAI.NumberTheory.Beal.JetBounds.MarkerReadings
public import OAI.NumberTheory.Beal.WindowPrice.Recession
public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.Calibration.PrimedEval
public import OAI.NumberTheory.Beal.Calibration.Fee
public import OAI.NumberTheory.Beal.Rate.Tactic
public import OAI.NumberTheory.Beal.Cone.Geometry
public import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
public import OAI.NumberTheory.Beal.Cone
public import OAI.NumberTheory.Beal.Bose.Existence
public import OAI.NumberTheory.Beal.Gauss.Existence
public import OAI.NumberTheory.Beal.Profile.Existence
public import OAI.NumberTheory.Beal.Degree.Penalty
public import OAI.NumberTheory.Beal.Sensor.Main
public import OAI.NumberTheory.Beal.WindowPrice.Existence
public import OAI.NumberTheory.Beal.NeutralSubstitution
public import OAI.NumberTheory.Beal.PrimeEstimate.Main
public import OAI.NumberTheory.Beal.JetBounds.LocalJets
public import OAI.NumberTheory.Beal.Calibration.Calibrate

@[expose] public section

/-!
# Positive-Weight Pair-Overlap Global Spectral Inequality (`r30_parallel_push`)

Replays the `OAI.NumberTheory.Beal.SpectralBound` global pipeline using `flagOverlap_pair`
in place of `JetAPI.flagOverlap`, adding the nonnegative finite-place bonus
`∑ᶠ v, v.place.weight * pairBonusExt s.band v.resPrime (s.flag v)` to the left-hand side of
`Spectral.Input.Bound`.
-/

noncomputable section
set_option autoImplicit false

namespace JSP000780.PosPairOverlap

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral ProbeCalculus WindowPrice Cone Profile Weighted
open NumberField Real Filter OAI.NumberTheory.Transcendence.Arith JSP000780.PairOverlap
open scoped Classical BigOperators

/-! ### Target bound and local bonus definitions -/

def localBonusExt {K : Type} [Field K] [NumberField K] (s : Spectral.Input K) (v : FinPlace K) : ℝ :=
  pairBonusExt s.band v.resPrime (s.flag v)

def BoundPairExt {K : Type} [Field K] [NumberField K] (s : Spectral.Input K) : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + localBonusExt s v + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)

def SpectralInequalityPairExt : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Spectral.Input K), BoundPairExt s

private def summandPair {K : Type} [Field K] [NumberField K] (s : Spectral.Input K)
    (v : FinPlace K) : ℝ :=
  summand s v + localBonusExt s v

private def chargePair {K : Type} [Field K] [NumberField K] (s : Spectral.Input K)
    (v : FinPlace K) : ℝ :=
  charge s v + Module.finrank ℚ K * localBonusExt s v

private def gainPair {K : Type} [Field K] [NumberField K] {s : Spectral.Input K}
    (z : Scene s) (v : FinPlace K) : ℝ :=
  z.gain v + Module.finrank ℚ K * localBonusExt s v

private def targetLPair {K : Type} [Field K] [NumberField K] (s : Spectral.Input K) : ℝ :=
  Module.finrank ℚ K * wsum (summandPair s) +
    2 * s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)

private theorem boundPair_iff {K : Type} [Field K] [NumberField K] (s : Spectral.Input K) :
    BoundPairExt s ↔ targetLPair s ≤ targetR s := by
  rw [targetLPair, targetR, add_le_add_iff_right,
    mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Module.finrank_pos)]
  have hfun : summandPair s = fun v =>
      (s.flag v).psi s.band + localBonusExt s v + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v := by
    funext v; simp only [summandPair, summand]; ring
  rw [hfun]; rfl

private theorem sum_chargePair {K : Type} [Field K] [NumberField K] {s : Spectral.Input K}
    (z : Scene s) :
    ∑ v ∈ z.small, v.place.weight * chargePair s v = targetLPair s := by
  have hb0 (v : FinPlace K) (hv : v ∉ z.small) : localBonusExt s v = 0 :=
    pairBonusExt_null s.band v.resPrime (z.covers.flag v hv)
  have hs0 (v : FinPlace K) (hv : v ∉ z.small) : summand s v = 0 := by
    have hf := z.covers.flag v hv
    simp [summand, hf.psi_eq_zero, hf.1, z.covers.delta v hv]
  have hts : Total (summand s) (wsum (summand s)) :=
    total_wsum' (z.small.finite_toSet.eventually_cofinite_notMem.mono hs0)
  have htb : Total (localBonusExt s) (∑ v ∈ z.small, v.place.weight * localBonusExt s v) := by
    have := total_wsum' (z.small.finite_toSet.eventually_cofinite_notMem.mono hb0)
    rwa [this.eq_sum z.small hb0] at this
  have htp : Total (summandPair s) (wsum (summand s) + ∑ v ∈ z.small, v.place.weight * localBonusExt s v) :=
    hts.add htb
  have htp' : Total (summandPair s) (wsum (summandPair s)) :=
    total_wsum' (z.small.finite_toSet.eventually_cofinite_notMem.mono fun v hv => by
      simp [summandPair, hs0 v hv, hb0 v hv])
  have hwsum : wsum (summandPair s) =
      wsum (summand s) + ∑ v ∈ z.small, v.place.weight * localBonusExt s v := by
    rw [htp'.eq_sum z.small (fun v hv => by simp [summandPair, hs0 v hv, hb0 v hv]),
      htp.eq_sum z.small (fun v hv => by simp [summandPair, hs0 v hv, hb0 v hv])]
  have hsum : ∑ v ∈ z.small, v.place.weight * chargePair s v =
      (∑ v ∈ z.small, v.place.weight * charge s v) +
        Module.finrank ℚ K * ∑ v ∈ z.small, v.place.weight * localBonusExt s v := by
    simp only [chargePair, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum, z.sum_charge, targetL, targetLPair, hwsum]
  ring

/-! ### Upgraded prepared scene -/

private def HasOverlapPair {K : Type} [Field K] [NumberField K]
    (s : Spectral.Input K) (v : FinPlace K) (t U loss : ℝ) (M : ℕ) : Prop :=
  ∀ {κ} (L : ScaledModel v κ) (hk : 0 < κ)
    (m : ℕ) [NeZero m] (_ : M ∣ m) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
    Nonempty (FlagOverlapBonus L hk s c d t U loss (localBonusExt s v) m)

private structure PreparedPair {K : Type} [Field K] [NumberField K]
    {s : Spectral.Input K} (z : Scene s) : Prop where
  leaf (v) : v ∈ z.small → LeafReady s v z.low (z.loss v)
  flagOverlap (v) : v ∈ z.small → HasOverlapPair s v z.t z.U (z.loss v) z.M

private theorem PreparedPair.toPrepared {K : Type} [Field K] [NumberField K]
    {s : Spectral.Input K} {z : Scene s} (hz : PreparedPair z) : Prepared z where
  leaf := hz.leaf
  flagOverlap v hv _ L hk m _ dvd c d hd :=
    ⟨(hz.flagOverlap v hv L hk m dvd c d hd).some.toFlagOverlap
      (pairBonusExt_nonneg s.band v.resPrime (s.flag v))⟩

private theorem exists_preparedPair {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [Profiles] (s : Spectral.Input K) :
    ∃ z : Scene s, PreparedPair z := by
  obtain ⟨S, hS⟩ := exists_covers s
  obtain ⟨b, hb⟩ := s.exists_bound_w
  obtain ⟨t, hwt, hbt⟩ := ((eventually_gt_atTop s.band.width).and
    (eventually_gt_atTop (b / 2))).exists
  have ht (v) : (s.flag v).w / 2 < t := by linarith [hb v]
  choose loss _ leaf flagOverlap using fun v => flagOverlap_pairExt s v t (ht v).le
  have hl : ∀ᶠ l in atTop, ∀ v ∈ S, LeafReady s v l (loss v) :=
    S.eventually_all.mpr fun v _ => leaf v
  obtain ⟨l, hlpos, hleaf⟩ := ((eventually_gt_atTop 0).and hl).exists
  have hU : ∀ᶠ U in atTop, ∀ v ∈ S, ∃ q > 0, HasOverlapPair s v t U (loss v) q :=
    S.eventually_all.mpr fun v _ => flagOverlap v
  obtain ⟨U, hU', htu, hu⟩ := (hU.and ((eventually_gt_atTop t).and
    (eventually_gt_atTop (t + b / 2)))).exists
  choose! q hq hp using hU'
  refine ⟨⟨S, hS, t, U, hwt, htu, ht, fun v => by linarith [hb v], l, hlpos, loss,
    ∏ v ∈ S, q v, Finset.prod_pos hq⟩, hleaf, ?_⟩
  intro v hv κ L hk m _ dvd
  exact hp v hv L hk m ((Finset.dvd_prod_of_mem q hv).trans dvd)

/-! ### Upgraded reserve upgrade and exchange -/

section ReserveExchange

variable {K : Type} [Field K] [NumberField K] {s : Spectral.Input K}
  {q : ℕ} {A : Type} [Fintype A]
  {S : State s q A} {v : FinPlace K}
  {L : ScaledModel v S.κ} {z : Scene s} {m : ℕ} [NeZero m] {H : ℝ}

private abbrev DoorsPair (z : Scene s) (L : ScaledModel v S.κ) (m : ℕ) [NeZero m] :=
  ∀ j : A × Fin q, FlagOverlapBonus L S.κ_pos s S.P.angle.cut (S.d j.1) z.t z.U
    (z.loss v) (localBonusExt s v) m

private def DoorsPair.toDoors (P : DoorsPair (S := S) (v := v) z L m) :
    Eval.Doors z L m :=
  fun j => (P j).toFlagOverlap (pairBonusExt_nonneg s.band v.resPrime (s.flag v))

omit [Fintype A] in
private theorem cap_allowance' (d H : ℝ) :
    (Probe.tap (up H) : Eval.Middle L m).cap (up d) =
      Asymptotic.const L.U (Eval.allowance S m d H) := by
  rw [Probe.cap, Probe.len_tap, Probe.len_tap, Asymptotic.mk_const, Asymptotic.mk_const,
    ← map_sub, Nat.card_fun, ModO.card, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow,
    Sector.dot_up, Sector.dot_up, Angle.mass_mid, Nat.card_eq_fintype_card,
    Eval.allowance, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  ring

private theorem peek_upgrade' (Q : Eval.Middle L m)
    (hle : Q ≤ Probe.tap (up H)) {d gain : ℝ}
    (hc : Asymptotic.const L.U gain ≤ Q.cap (up d))
    (f : S.P.Assign → Coord s.m → 𝓞 K) :
    Afford (Eval.peek (Probe.tap (up H) : Eval.Middle L m) f) (Eval.peek Q f)
      (Eval.allowance S m d H - gain) := by
  unfold Afford Eval.peek
  refine (Probe.read_ub (.of_forall fun _ => S.P.typed _) _ _).weaken ?_
  rw [Probe.defect_focus _ _ _ S.P.angle.mid_le, Probe.defect_of_ge hle,
    map_sub, ← cap_allowance']
  unfold Probe.cap at *
  exact le_sub_comm.mp (by rwa [sub_sub_sub_cancel_left])

private theorem afford_sup' {R T B : Read L.series (fun _ => S.P.env)} {c d : ℝ}
    (h : Afford R B c) (k : Afford T B d) : Afford (R ⊔ T) B (c + d) := by
  unfold Afford at *
  simpa using h.sup k

private theorem upgradePair [Nonempty A] (P : DoorsPair (S := S) (v := v) z L m)
    (hr : Ready z S m H) :
    Afford ((S.archivePlus m H).read L) (Eval.reserveReading P.toDoors)
      (S.denom * (S.resCost .idle m H - gainPair z v)) := by
  rw [mul_sub, ← S.sum_j_const (gainPair z v), S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  let both (j : A × Fin q) :=
    Eval.peek (Probe.tap (up H) : Eval.Middle L m) (S.X j) ⊔
    Eval.peek (Probe.tap (up H) : Eval.Middle L m) (S.Z j)
  have hrsv : (S.reserve .idle m H).read L ≤ Finset.univ.sup both := by
    refine Read.le_iff.mpr fun W x hx => (Eval.sees_idle_reserve hx.assigns).mpr fun j => ?_
    obtain ⟨a, b⟩ := World.sees_sup.mp ((World.sees_finset_sup.mp hx).2 j (Finset.mem_univ j))
    exact ⟨(Eval.sees_peek_tap hx.assigns _).mp a, (Eval.sees_peek_tap hx.assigns _).mp b⟩
  rw [State.archivePlus, add_comm, Test.read_add]
  refine (Afford.sum ?_).attach.mono (sup_le_sup hrsv le_sup_left) le_rfl
  intro j
  rw [Fintype.sum_sum_type, add_sub_assoc]
  simp only [Act.idle, add_zero]
  have hX : Afford (Eval.peek (Probe.tap (up H) : Eval.Middle L m) (S.X j))
      (Eval.reserveReading P.toDoors) (Eval.allowance S m (S.d j.1) H) := by
    let d := S.d j.1
    have hle : d ≤ H := (le_add_of_nonneg_right z.U_pos.le).trans (hr.ceil _)
    rw [← sub_zero (Eval.allowance ..)]
    refine (peek_upgrade' (Probe.tap (up d))
      (Probe.tap_mono (by simp [hle])) (by simp [Probe.cap, d]) _).mono le_rfl ?_
    refine le_trans ?_ le_sup_left
    exact Read.le_iff.mpr fun W x hx => (Eval.sees_peek_tap hx.assigns (S.X j)).mpr
      ((Eval.sees_archive.mp hx).2.1 j).dvd
  have hZ : Afford (Eval.peek (Probe.tap (up H) : Eval.Middle L m) (S.Z j))
      (Eval.reserveReading P.toDoors)
      (Eval.allowance S m (S.d j.1) H - S.P.angle.ω * gainPair z v) := by
    have hle := (P j).ceil.trans (Probe.tap_mono (b := up H)
      (fun _ _ => by simpa using hr.ceil j.1))
    refine (peek_upgrade' (P j).probe hle ?_ (S.Z j)).mono le_rfl
      (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl))
    refine le_trans (le_of_eq ?_) (P j).le_cap
    congr 1; rw [Angle.cut_J, Angle.mass_mid]; unfold gainPair Scene.gain; ring
  exact afford_sup' hX hZ

private theorem decouple' (P : Eval.Doors z L m) (hr : Ready z S m H) :
    ((S.flagTest z.U z.t v).read L).cost + (Eval.reserveReading P).cost ≤
      ((S.mixTest z.U z.t v).read L).cost + (S.archive.read L).cost := by
  conv_rhs => rw [← Read.prod_cost, ← Read.cost_comap (.of_forall fun _ => S.swapZ_isIso)]
  refine Read.cost_decouple ?_ (Read.tap (up H) (fun _ => id)) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local), World.sees_prod,
      World.sees_right]
    rintro ⟨ha, h, k⟩
    exact ⟨ha, Eval.reserveReading_unswap P (x := fun n w => (x n w).1)
      hr (World.assigns_prod.mp ha).2 h k⟩
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local),
      World.sees_prod, World.sees_left, World.sees_right, World.sees_tap]
    rintro ⟨⟨ha, h, k⟩, -, -, ht⟩
    obtain ⟨hx, hy⟩ := World.assigns_prod.mp ha
    exact ⟨ha, Eval.flag_unswap hr hx hy h k ht⟩

end ReserveExchange

private theorem exchange_lab_pair {K : Type} [Field K] [NumberField K]
    {s : Spectral.Input K} {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
    {S : State s q A} {v : FinPlace K} (L : ScaledModel v S.κ) [L.WindowLaws]
    {z : Scene s} {m : ℕ} {H : ℝ}
    (hz : PreparedPair z) (hv : v ∈ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (S.flagTest z.U z.t v) +
      S.cost L.testPrice (S.archivePlus m H) - S.resCost .idle m H + gainPair z v ≤
    S.cost L.testPrice (S.mixTest z.U z.t v) + S.cost L.testPrice S.archive := by
  have : NeZero m := ⟨hr.m_pos.ne'⟩
  let P : DoorsPair (S := S) (v := v) z L m := fun j =>
    (hz.flagOverlap v hv L S.κ_pos m hr.dvd S.P.angle.cut _ (hr.basal j.1)).some
  rw [show ∀ a b c : ℝ, a - b + c = a - (b - c) by intros; ring, sub_le_iff_le_add]
  unfold State.cost
  rw [← add_div, ← add_div, div_le_iff₀' hr.denom_pos, mul_add, mul_div_cancel₀ _ hr.denom_pos.ne',
    ← Asymptotic.const_le (u := L.U)]
  simp only [map_add, L.const_testPrice]
  calc
    _ ≤ _ := add_le_add le_rfl (Read.UB.cost (upgradePair P hr))
    _ ≤ _ := by rw [← add_assoc]; exact add_le_add (decouple' P.toDoors hr) le_rfl

/-! ### Record, source, and global bound with bonus -/

private structure RecordPair {K : Type} [Field K] [NumberField K]
    {s : Spectral.Input K} {q : ℕ} {A : Type} [Fintype A]
    (z : Scene s) (S : State s q A) (m : ℕ) (H : ℝ)
    (C : TestPrice K) (W : FinPlace K → TestPrice K) : Prop where
  base : Record z S m H C W
  exchangePair (v) : v ∈ z.small →
    S.cost (W v) (S.flagTest z.U z.t v) +
      S.cost (W v) (S.archivePlus m H) - S.resCost .idle m H + gainPair z v ≤
    S.cost (W v) (S.mixTest z.U z.t v) + S.cost (W v) S.archive

private theorem slot_request' {K : Type} [Field K] [NumberField K]
    {s : Spectral.Input K} {q : ℕ} {A : Type} [Fintype A]
    {S : State s q A} {v : FinPlace K} {z : Scene s} {m : ℕ} {H : ℝ}
    (hr : Ready z S m H) {L : ScaledModel v S.κ} {W : World L.series}
    {x : W.Val (fun _ => S.P.Assign)} {r : ℝ} (hr0 : 0 < r)
    (hx : W.Sees (((S.neutralTest z.U).scale r).read L) x)
    (j : A × Fin q) (τ : Gal(K/ℚ)) :
    ∃ slot : W.Val (fun _ => 𝓞 K),
      L.Feeds W S.P.angle.cut ⟨τ, S.band⟩ (r * (S.d j.1 + z.U)) slot ∧
      W.HasTapMod S.P.angle.cut (r * (S.d j.1 + z.U)) 0
        (fun n w => slot n w - ∑ i, s.L (s.slot τ) i * (S.signals z.t).y j (x n w) i) := by
  simp only [State.neutralTest, State.marks, State.lockTest, map_add, Test.read_add,
    World.sees_sup] at hx
  obtain ⟨⟨-, hn⟩, hc, -⟩ := hx
  refine ⟨_, Eval.feeds_scaled hn j ?_ τ, ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr.top _) hr0.le
  simp only [map_sum, State.scale_ask, Test.read_sum, World.sees_finset_sup,
    State.sees_ask, Finset.mem_univ, forall_true_left] at hc
  exact ((hc.2 j).2 (s.slot τ)).2

private theorem recordPair {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K]
    {s : Spectral.Input K} {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
    {S : State s q A} {z : Scene s} {m : ℕ} {H : ℝ}
    (P : System K) (hz : PreparedPair z) (hr : Ready z S m H)
    (rule : NeutralSubstitution.Rule P s) :
    RecordPair z S m H P.C (fun v => P.W v S.κ) where
  base := {
    neutral F hd := by
      simp only [State.cost, ← sub_div, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hr.denom_pos.le
      have hl : (S.signals z.t).Large s :=
        ⟨fun j => z.width_lt.le.trans (le_add_of_nonneg_left (hr.basal j.1)),
         fun j v => (z.flag_lt v).le.trans (le_add_of_nonneg_left (hr.basal j.1))⟩
      have hsup (v : FinPlace K) :
          NeutralSubstitution.Supply s (S.signals z.t) (S.neutralTest z.U) S.κ_pos
            (z.U - z.t) v := by
        intro a ha _ L W x hx j τ
        rw [show (S.signals z.t).t j + (z.U - z.t) = S.d j.1 + z.U by
          simp only [State.signals]; ring]
        rw [map_add, Test.read_add, World.sees_sup] at hx
        obtain ⟨slot, hs, ht⟩ := slot_request' hr ha hx.1 j τ
        rw [← sub_sub_cancel slot (fun i w => ∑ k,
          s.L (s.slot τ) k * (S.signals z.t).y j (x i w) k)]
        exact hs.sub (.exact ht)
      simpa only [State.neutralTest_add, sub_zero, State.fee_neutralTest, State.flagTest]
        using rule _ _ hl (S.neutralTest_pure z.U) S.κ_pos (sub_pos.mpr z.t_lt)
          (.of_forall hsup) z.small F
          (fun v hv => by_contra fun h => hv (z.covers.flag v h).1) hd
    archive v := div_le_div_of_nonneg_right (P.dom v S.κ_pos S.archive_pure) hr.denom_pos.le
    archivePlus v := by
      rw [State.cost, State.cost, ← sub_div, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hr.denom_pos.le
      simpa only [Finset.sum_singleton, State.fee_archivePlus] using
        P.pf_pure S.κ_pos {v} (S.archivePlus_pure m H)
    recession v T ht l h0 hl := by
      have htop := hr.top_pos
      have hs : l / S.top ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg h0 htop.le, (div_le_one htop).mpr hl⟩
      simp only [State.cost, ← mul_div_assoc, ← add_div, add_comm S.marks]
      exact div_le_div_of_nonneg_right
        (P.recession_add v S.κ_pos hs ht.pure S.marks) hr.denom_pos.le
    near v hv := by
      unfold State.cost
      transfer_price (P.W_transfer v S.κ_pos)
      exact fun L => near_lab L hz.toPrepared hv hr
    far v hv := by
      unfold State.cost
      transfer_price (P.W_transfer v S.κ_pos)
      exact fun L => far_lab L hv hr
    exchange v hv := by
      unfold State.cost
      transfer_price (P.W_transfer v S.κ_pos)
      exact fun L => exchange_lab L hz.toPrepared hv hr }
  exchangePair v hv := by
    unfold State.cost
    transfer_price (P.W_transfer v S.κ_pos)
    exact fun L => exchange_lab_pair L hz hv hr

private theorem settled_bound_pair {K : Type} [Field K] [NumberField K]
    {s : Spectral.Input K} {q : ℕ} {A : Type} [Fintype A]
    {z : Scene s} {S : State s q A} {g : Rate} {ε : ℝ} {m : ℕ}
    {C : TestPrice K} {W : FinPlace K → TestPrice K}
    (h : Settled z S g ε m C W)
    (hex : ∀ v ∈ z.small,
      S.cost (W v) (S.flagTest z.U z.t v) +
        S.cost (W v) (S.archivePlus m (g.r 500000)) - S.resCost .idle m (g.r 500000) +
        gainPair z v ≤
      S.cost (W v) (S.mixTest z.U z.t v) + S.cost (W v) S.archive) :
    targetLPair s ≤ targetR s + z.penalty * ε := by
  have recede (v : FinPlace K) (T : Test K S.P.env) (ht : T.Taps)
      {anchor ch : ℝ} (moved : S.cost C (S.marks + T) ≤ anchor + ch)
      (bare : S.cost C T ≤ anchor - S.budget + g.r 40000)
      {l saving : ℝ} (hn : 0 ≤ l) (hl : l ≤ S.top)
      (shallow_bound : S.cost (W v) (shallow S l) ≤ capAt S l - saving) :
      saving - ch - (margin S g * l - l / S.top * ch) ≤
        anchor - S.cost (W v) (S.marks + T) := by
    have htop := h.ready.top_pos
    have hmi : margin S g * l = capAt S l + l / S.top * (g.r 40000 - S.budget) := by
      unfold margin capAt State.budget; field_simp; ring
    rw [hmi]
    have r := h.record.recession v T ht l hn hl
    have hr0 := div_nonneg hn htop.le
    have hr1 := sub_nonneg.mpr ((div_le_one htop).mpr hl)
    linear_combination r + shallow_bound + (1 - l / S.top) * moved + (l / S.top) * bare
  have mixed_lower (v : FinPlace K) (hv : v ∈ z.small) :
      4 * z.loss v - z.change v - 2 * ε ≤
        S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.mixTest z.U z.t v) := by
    have hm : S.cost C (S.mixTest z.U z.t v) ≤
        S.cost C (S.pureTest z.U z.t) + (z.change v + ε) := by
      rw [← add_assoc]; exact h.good.mixed v hv
    refine le_trans ?_
      (recede v _ (S.taps_taps _) hm (h.good.mixedBare v hv)
        z.low_pos.le h.ready.low_le (h.record.near v hv))
    linear_combination h.balanced.low v hv
  have near_lower_pair (v : FinPlace K) (hv : v ∈ z.small) :
      v.place.weight * chargePair s v - (3 * v.place.weight + 1) * ε ≤
        v.place.weight *
          (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
    have reserve : S.cost C S.archive + S.resCost .idle m (g.r 500000) ≤
        S.cost C (S.archivePlus m (g.r 500000)) + ε :=
      h.good.sharp
    have plus := (h.record.archivePlus v).trans h.balanced.oldFee
    have hw := v.place.weight_pos
    have hcp : chargePair s v = gainPair z v + 4 * z.loss v - z.change v := by
      unfold chargePair gainPair; rw [z.charge_eq]; ring
    rw [hcp]
    linear_combination plus + v.place.weight *
      (reserve + h.record.archive v + hex v hv + mixed_lower v hv)
  have neutral_rhs :
      S.cost C (S.pureTest z.U (z.t - s.band.width)) -
        S.cost C (S.pureTest z.U z.t) + S.κ * S.marks.fee / S.denom ≤
      targetR s + backlog S + (2 + 4 * Module.finrank ℚ K * s.band.width) * ε := by
    have hc := h.good.pure
    unfold State.b at hc
    unfold targetR backlog
    linear_combination hc + h.balanced.fee
  obtain ⟨P, hd, hb⟩ := h.balanced.solvency
  have small :
      targetLPair s - (∑ v ∈ z.small, (3 * v.place.weight + 1)) * ε ≤
      ∑ v ∈ z.small, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.flagTest z.U z.t v)) := by
    rw [← sum_chargePair z, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum near_lower_pair
  have large :
      backlog S - ε ≤
      ∑ v ∈ overPrimes K P, v.place.weight *
        (S.cost C (S.pureTest z.U z.t) - S.cost (W v) (S.pureTest z.U z.t)) := by
    refine hb.trans ?_
    rw [← sum_overPrimes K]
    refine Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (h.far_lower v ?_) v.place.weight_pos.le
    exact fun hv' => Finset.disjoint_left.mp hd hv' hv
  have joint := (add_le_add small large).trans ((h.record.neutral _ hd).trans neutral_rhs)
  unfold Scene.penalty
  linear_combination joint

private theorem eventually_balanced_pair {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {s : Spectral.Input K} (z : Scene s) (hp : PrimeEstimate.Result) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, ε ∈ Set.Icc (g.r (-1)) 1 → S.Regular g ε →
        Balanced z S g ε := by
  have hmargin : ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε →
        margin S g ∈ Set.Icc 0 (g.r (-150000)) := by
    filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
      Rate.big_n (Module.finrank ℚ K)] with g hcard hrank q A _ _ S ε hr
    unfold margin
    constructor <;> rates [hr.top, hr.eta, S.h_nonneg, hr.h_le]
  let rangeOf (g : Rate) := Echo.primes (g.r 48000) (g.r 71000)
  have hdisj : ∀ᶠ g : Rate in atTop, Disjoint z.small (overPrimes K (rangeOf g)) := by
    simp only [Finset.disjoint_left, mem_overPrimes]
    refine z.small.eventually_all.mpr fun v _ => ?_
    filter_upwards [Rate.big_r (log v.resPrime.val)] with g h hv
    have hlo := (Echo.mem_primes.mp hv).1
    exact not_lt.mpr (hlo.trans h) (by rates)
  have hclear : ∀ᶠ g : Rate in atTop, Echo.Clear (g.r 48000) (g.r (-1000000)) := by
    obtain ⟨c, hc, h⟩ := Echo.eventually_clear hp
    filter_upwards [(Rate.tendsto_atTop (k := 48000) (by decide)).eventually h,
      Rate.small hc] with g hg hc'
    exact hg _ (by rates)
  have hsolv : ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, g.r (-1) ≤ ε → S.Regular g ε →
        backlog S - ε ≤ ∑ p ∈ rangeOf g, (S.rebate p - margin S g * Echo.depth s.band p) := by
    filter_upwards [hclear, hmargin, Rate.both s.band.pos,
      Rate.both s.band.hi_pos, Rate.big_r s.band.len, Rate.both s.band.width_pos] with
      g hc hm hlo hhi hlen hw q A _ _ S ε hε hr
    have hm' := hm S hr
    have hd := hc.sum_depth s.band (w := g.r 71000) (by rates)
    have herr :
        4 * s.band.width * g.r (-1000000) * S.h +
          margin S g * (∑ p ∈ Echo.primes (g.r 48000) (g.r 71000), Echo.depth s.band p) ≤ ε := by
      rates [hr.h_le]
    have hr' := hr.sum_rebate hc (w := g.r 71000) (by rates) (by rates)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, backlog]
    linear_combination hr' + herr
  have hchange : ∀ᶠ g : Rate in atTop, ∀ v ∈ z.small, |z.change v| ≤ g.r 1 :=
    z.small.eventually_all.mpr fun v _ => Rate.big_r _
  filter_upwards [State.eventually_old_fee s, State.eventually_fee s,
    hmargin, Rate.both z.low_pos, hchange, hdisj, hsolv] with
    g hold hfee hm hlow hc hd hs q A _ _ S ε hε hr
  exact {
    oldFee := (hold S hr hε.2).trans (by rates)
    fee := (hfee S hr hε.2).trans (by gcongr; rates)
    low v hv := by rates [hm S hr, hr.top, hc v hv]
    solvency := ⟨rangeOf g, hd, hs S hε.1 hr⟩ }

/-- Unconditional global spectral inequality upgraded with `pairBonusExt`. -/
theorem spectral_inequality_pairExt : SpectralInequalityPairExt := by
  intro K _ _ _ _ s
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  obtain ⟨P⟩ := WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K
  have := Jets.jets K
  have hrule : NeutralSubstitution.Rule P s := NeutralSubstitution.rule PrimeEstimate.result P s
  have hcold := Calibration.calibrate s P
  obtain ⟨z, hz⟩ := exists_preparedPair s
  rw [boundPair_iff]
  have hlim : Tendsto (fun r : Rate => targetR s + z.penalty * r.r (-500))
      atTop (nhds (targetR s)) := by
    simpa using tendsto_const_nhds (x := targetR s) |>.add
      ((Rate.tendsto_zero (k := -500) (by decide)).const_mul z.penalty)
  apply ge_of_tendsto hlim
  have hready_ev : ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε →
        ∀ {m : ℕ}, 0 < m → z.M ∣ m → Ready z S m (g.r 500000) := by
    filter_upwards [Rate.big_r z.U, Rate.big_r z.low, Rate.big_r (2 / s.band.lo)] with
      g hU hlow hfar q A _ S ε hr m hm hM
    exact {
      q_pos := by rates [hr.q_lo]
      m_pos := hm
      dvd := hM
      basal x := (hr.d_bounds x).1
      top x := by rates [hr.d_bounds x, hr.top]
      ceil x := by rates [hr.d_bounds x]
      len := hr.len
      low_le := by rates [hr.top]
      far_le := by rates [hr.top] }
  filter_upwards [hcold z.U z.t z.width_lt z.t_lt z.flag_lt z.flag_add_lt
    z.small z.M z.M_pos] with r hr
  obtain ⟨g, ⟨q, A, _, _, S, m, hm, hM, hgood⟩, hε, hrdy, hbal⟩ :=
    (hr.and ((Rate.small (r.r_pos (-500))).and
      (hready_ev.and (eventually_balanced_pair z PrimeEstimate.result)))).exists
  have hready := hrdy S hgood.toRegular hm hM
  have hrec := recordPair P hz hready hrule
  have hset : Settled z S g (r.r (-500)) m P.C (fun v => P.W v S.κ) :=
    ⟨hready, hrec.base, hgood, hbal S ⟨hε, by rates r⟩ hgood.toRegular⟩
  exact settled_bound_pair hset hrec.exchangePair

end JSP000780.PosPairOverlap
