module
public import OAI.NumberTheory.Beal.Cyclic.DegreeTwelveBound
public import OAI.NumberTheory.Beal.Cyclic.Bridge
public import OAI.NumberTheory.Beal.Cyclic.LocalBridge
public import OAI.NumberTheory.Beal.Cyclic.Rational
public import OAI.NumberTheory.Beal.Cyclic.RationalBounds
public import OAI.NumberTheory.Beal.Main
public import Erdos939.FinalAssembly

@[expose] public section

open scoped Classical BigOperators
noncomputable section
namespace JSP000780.UnconditionalBounds

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open JSP000780.Targets JSP000780.Assembly

/-- Unconditional global cyclic spectral theorem from upstream `OAI.NumberTheory.Beal`. -/
theorem cyclic_global_unconditional : Global Shape.Local :=
  global_of_spectral Spectral.inequality localBridge

/-- Any `4`-full natural number is `3`-full. -/
theorem full_three_of_full_four {n : ℕ} (h : OAI.NumberTheory.Beal.Full 4 n) :
    OAI.NumberTheory.Beal.Full 3 n :=
  fun p hp hdiv => le_trans (by decide : 3 ≤ 4) (h p hp hdiv)

/-- **Unconditional effective logarithmic upper bound for coprime `4`-full sums:**
Every coprime `Full 4` triple `a + b = c` (`0 < a`, `0 < b`) satisfies `Real.log c < 139`,
proved unconditionally from `OAI.NumberTheory.Beal.Cyclic.DegreeTwelve.via_global`
with zero custom axioms and zero `FourFullXInput` hypothesis. -/
theorem four_full_log_c_lt_139 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full 4 c) :
    Real.log (c : ℝ) < 139 := by
  by_cases h60 : Real.log (c : ℝ) < 60
  · linarith
  · push Not at h60
    have hc_pos : 0 < c := by omega
    obtain ⟨_, hbc, hac⟩ := coprime_sum_pairwise hab he
    have hprim : PrimitiveSum c a b :=
      ⟨hc_pos, ha, hb, hac.symm, hab, hbc.symm, Or.inl he.symm⟩
    have hmax : max c (max a b) = c := by omega
    have hht : 60 ≤ logHt c a b := by
      unfold logHt
      rw [hmax]
      exact h60
    have hvia := DegreeTwelve.via_global cyclic_global_unconditional hprim
      (full_three_of_full_four fc) fa fb hht
    have hc_real_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show a ≤ c by omega)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show b ≤ c by omega)
    have hsqrt_le : Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≤ 2 * Real.sqrt (c : ℝ) := by
      linarith [Real.sqrt_le_sqrt ha_le, Real.sqrt_le_sqrt hb_le]
    have hsqrt_pos : 0 < Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) := by
      have h1 : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ha)
      have h2 : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hb)
      linarith
    have hlog_sqrt :
        Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) ≤
          Real.log 2 + Real.log (c : ℝ) / 2 := by
      calc
        Real.log (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))
            ≤ Real.log (2 * Real.sqrt (c : ℝ)) := Real.log_le_log hsqrt_pos hsqrt_le
        _ = Real.log 2 + Real.log (Real.sqrt (c : ℝ)) :=
            Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hc_real_pos).ne'
        _ = Real.log 2 + Real.log (c : ℝ) / 2 := by rw [Real.log_sqrt hc_real_pos.le]
    have hlog2 : Real.log 2 < 7 / 10 := by
      linarith [Real.log_two_lt_d9]
    -- `0.2001 * log c ≤ 4.39 + (log 2 + log c / 2) / 3`
    -- `⇒ (0.2001 - 1/6) * log c ≤ 4.39 + (log 2) / 3 < 4.624`
    -- `⇒ log c < 138.31 < 139`
    linarith

/-- **Unconditional explicit integer upper bound:**
Every coprime `Full 4` triple `a + b = c` (`0 < a`, `0 < b`) satisfies `c < 2 ^ 201`. -/
theorem four_full_c_lt_pow201 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full 4 c) :
    c < 2 ^ 201 := by
  have hlog : Real.log (c : ℝ) < 139 := four_full_log_c_lt_139 ha hb he hab fa fb fc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have h201 : (139 : ℝ) < Real.log ((2 ^ 201 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have hlt_real : (c : ℝ) < ((2 ^ 201 : ℕ) : ℝ) := by
    have h := hlog.trans h201
    rwa [Real.log_lt_log_iff hc_pos (by positivity)] at h
  exact_mod_cast hlt_real

/-- **Unconditional finite-window confinement (combining `Mask42` + `DegreeTwelve`):**
Every coprime `Full 4` triple `a + b = c` (`0 < a`, `0 < b`) lies strictly inside the
finite integer window `2 ^ 42 ≤ c ∧ c < 2 ^ 201`. -/
theorem four_full_c_in_finite_window {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full 4 c) :
    2 ^ 42 ≤ c ∧ c < 2 ^ 201 := by
  refine ⟨?_, four_full_c_lt_pow201 ha hb he hab fa fb fc⟩
  by_contra hlt
  push Not at hlt
  exact no_four_full_sum_below_42 fa fb fc hab hlt he

/-- Every element `S ∈ Erdos939.Erdos939Sums 4` has its sum strictly inside the
finite window `2 ^ 42 ≤ ∑ s ∈ S, s < 2 ^ 201`. -/
theorem erdos939_r4_sum_in_finite_window {S : Finset ℕ}
    (hS : S ∈ Erdos939.Erdos939Sums 4) :
    2 ^ 42 ≤ ∑ s ∈ S, s ∧ ∑ s ∈ S, s < 2 ^ 201 := by
  rw [← erdos939Sums_r4_eq_formalConjectures] at hS
  rcases hS with ⟨hcard, hcop, hsum_full, hmem⟩
  have hcard2 : S.card = 2 := by simpa using hcard
  obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp hcard2
  have ha_mem := hmem a (by simp)
  have hb_mem := hmem b (by simp)
  have hab_cop : Nat.Coprime a b := by
    have hgcd : ({a, b} : Finset ℕ).gcd id = 1 := hcop
    rw [Finset.gcd_insert, Finset.gcd_singleton] at hgcd
    simpa [Nat.Coprime, gcd] using hgcd
  have hsum_eq : ∑ s ∈ ({a, b} : Finset ℕ), s = a + b := Finset.sum_pair hab_ne
  rw [hsum_eq] at hsum_full ⊢
  exact four_full_c_in_finite_window ha_mem.1 hb_mem.1 rfl hab_cop
    ha_mem.2 hb_mem.2 hsum_full

/-- **Tight unconditional explicit integer upper bound (`c < 2 ^ 74`):**
Every coprime `Full 4` triple `a + b = c` (`0 < a`, `0 < b`) satisfies `c < 2 ^ 74`,
proved unconditionally from `OAI.NumberTheory.Beal.Cyclic.rationalBounds` (`Fiber.four` / `Shape.square`). -/
theorem four_full_c_lt_pow74 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full 4 c) :
    c < 2 ^ 74 := by
  have hc_pos : 0 < c := by omega
  obtain ⟨_, hbc, hac⟩ := coprime_sum_pairwise hab he
  have hprim : PrimitiveSum c a b :=
    ⟨hc_pos, ha, hb, hac.symm, hab, hbc.symm, Or.inl he.symm⟩
  have hmax : max c (max a b) = c := by omega
  have hlt := (rationalBounds cyclic_global_unconditional).c4_lt hprim fc fa fb
  rwa [hmax] at hlt

/-- **Tight unconditional logarithmic upper bound (`Real.log c < 52`):** -/
theorem four_full_log_c_lt_52 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full 4 c) :
    Real.log (c : ℝ) < 52 := by
  have h74 : c < 2 ^ 74 := four_full_c_lt_pow74 ha hb he hab fa fb fc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hlt_real : (c : ℝ) < ((2 ^ 74 : ℕ) : ℝ) := by exact_mod_cast h74
  have hlog_lt : Real.log (c : ℝ) < Real.log ((2 ^ 74 : ℕ) : ℝ) :=
    (Real.log_lt_log_iff hc_pos (by positivity)).mpr hlt_real
  have h74_log : Real.log ((2 ^ 74 : ℕ) : ℝ) < 52 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  linarith

/-- **Tight 32-bit unconditional finite-window confinement (`2 ^ 42 ≤ c < 2 ^ 74`):**
Combines `Mask42` (`no_four_full_sum_below_42`) and `rationalBounds.c4_lt` (`c < 2 ^ 74`). -/
theorem four_full_c_in_window74 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : JSP000780.Targets.Full 4 a)
    (fb : JSP000780.Targets.Full 4 b)
    (fc : JSP000780.Targets.Full 4 c) :
    2 ^ 42 ≤ c ∧ c < 2 ^ 74 := by
  refine ⟨?_, four_full_c_lt_pow74 ha hb he hab fa fb fc⟩
  by_contra hlt
  push Not at hlt
  exact no_four_full_sum_below_42 fa fb fc hab hlt he

/-- Every element `S ∈ Erdos939.Erdos939Sums 4` has its sum strictly inside the
32-bit finite window `2 ^ 42 ≤ ∑ s ∈ S, s < 2 ^ 74`. -/
theorem erdos939_r4_sum_in_window74 {S : Finset ℕ}
    (hS : S ∈ Erdos939.Erdos939Sums 4) :
    2 ^ 42 ≤ ∑ s ∈ S, s ∧ ∑ s ∈ S, s < 2 ^ 74 := by
  rw [← erdos939Sums_r4_eq_formalConjectures] at hS
  rcases hS with ⟨hcard, hcop, hsum_full, hmem⟩
  have hcard2 : S.card = 2 := by simpa using hcard
  obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp hcard2
  have ha_mem := hmem a (by simp)
  have hb_mem := hmem b (by simp)
  have hab_cop : Nat.Coprime a b := by
    have hgcd : ({a, b} : Finset ℕ).gcd id = 1 := hcop
    rw [Finset.gcd_insert, Finset.gcd_singleton] at hgcd
    simpa [Nat.Coprime, gcd] using hgcd
  have hsum_eq : ∑ s ∈ ({a, b} : Finset ℕ), s = a + b := Finset.sum_pair hab_ne
  rw [hsum_eq] at hsum_full ⊢
  exact four_full_c_in_window74 ha_mem.1 hb_mem.1 rfl hab_cop
    ha_mem.2 hb_mem.2 hsum_full

/-- **Unconditional finiteness of Erdős Problem #939 at `r = 4`:**
`Erdos939.Erdos939Sums 4` is finite (every `S` is a subset of `Finset.range (2 ^ 74)`). -/
theorem erdos939_r4_finite : (Erdos939.Erdos939Sums 4).Finite := by
  refine ((Finset.range (2 ^ 74)).powerset.finite_toSet).subset ?_
  intro S hS
  have hwin := erdos939_r4_sum_in_window74 hS
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro x hx
  rw [Finset.mem_range]
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun s : ℕ => s) (fun _ _ => Nat.zero_le _) hx) hwin.2

#print axioms cyclic_global_unconditional
#print axioms four_full_log_c_lt_139
#print axioms four_full_c_lt_pow201
#print axioms four_full_c_in_finite_window
#print axioms erdos939_r4_sum_in_finite_window
#print axioms four_full_c_lt_pow74
#print axioms four_full_log_c_lt_52
#print axioms four_full_c_in_window74
#print axioms erdos939_r4_sum_in_window74
#print axioms erdos939_r4_finite

end JSP000780.UnconditionalBounds
