module
public import Erdos939.Targets

@[expose] public section

namespace JSP000780.Targets

/-- The source-level `Finset.Coprime` predicate used by FormalConjectures
is exactly the finite gcd predicate used in this target specification. -/
theorem setCoprime_pair_iff (a b : ℕ) :
    SetCoprime ({a, b} : Finset ℕ) ↔ Nat.Coprime a b := by
  simp only [SetCoprime, Finset.gcd_insert, Finset.gcd_singleton, normalize_eq]
  rfl

/-- Monotonicity in the powerfulness exponent, matching `OAI.Full.mono`. -/
theorem full_mono {m k n : ℕ} (h : Full k n) (hmk : m ≤ k) : Full m n := by
  intro p hp hdiv
  exact Nat.le_trans hmk (h p hp hdiv)

/-- Two is not 4-full: its unique prime divisor occurs only once. -/
theorem not_full_four_two : ¬ Full 4 2 := by
  intro h
  have hineq : 4 ≤ (2 : ℕ).factorization 2 := h 2 Nat.prime_two (dvd_rfl)
  rw [Nat.Prime.factorization_self Nat.prime_two] at hineq
  have hbad : ¬ 4 ≤ 1 := by decide
  exact hbad hineq

/-- The primary four-full target implies its higher-powerful extension. -/
theorem fourFull_implies_higherPowerful :
    Target_JSP000780_FourFull → Target_JSP000780_HigherPowerful := by
  intro h r hr a b c ha hb hc hab hfa hfb hfc
  exact h a b c ha hb hc hab (full_mono hfa hr)
    (full_mono hfb hr) (full_mono hfc hr)

/-- The primary two-summand formulation is exactly the emptiness of the
`r = 4` Erdős-939 finite-set predicate. -/
theorem fourFull_iff_erdos939_r4_empty :
    Target_JSP000780_FourFull ↔ Target_Erdos939_r4_Empty := by
  constructor
  · intro h
    change Erdos939Sums 4 = ∅
    ext S
    constructor
    · intro hS
      change S.card = 4 - 2 ∧ SetCoprime S ∧ Full 4 (∑ s ∈ S, s) ∧
        (∀ s ∈ S, 0 < s ∧ Full 4 s) at hS
      rcases hS with ⟨hcard, hcop, hsum, hmembers⟩
      have hcard2 : S.card = 2 := by simpa using hcard
      rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, hS_eq⟩
      have ha_mem : a ∈ S := by rw [hS_eq]; simp
      have hb_mem : b ∈ S := by rw [hS_eq]; simp
      have ha := hmembers a ha_mem
      have hb := hmembers b hb_mem
      have hcop' : SetCoprime ({a, b} : Finset ℕ) := by simpa [hS_eq] using hcop
      have hcopab : Nat.Coprime a b := (setCoprime_pair_iff a b).mp hcop'
      have hsum_eq : (∑ s ∈ S, s) = a + b := by
        rw [hS_eq]
        exact Finset.sum_pair hab
      have hsum_full : Full 4 (a + b) := by simpa [hsum_eq] using hsum
      exact (h a b (a + b) ha.1 hb.1 (Nat.add_pos_left ha.1 b)
        hcopab ha.2 hb.2 hsum_full) rfl
    · simp
  · intro hempty
    change Erdos939Sums 4 = ∅ at hempty
    intro a b c ha hb hc hab hfa hfb hfc hEq
    have habne : a ≠ b := by
      intro heq
      have hcop_self : Nat.Coprime a a := by simpa [heq] using hab
      subst b
      have ha_one : a = 1 := by simpa [Nat.Coprime, Nat.gcd_self] using hcop_self
      subst a
      have hc_two : c = 2 := by simpa using hEq.symm
      exact not_full_four_two (by simpa [hc_two] using hfc)
    have hsum_eq : (∑ s ∈ ({a, b} : Finset ℕ), s) = a + b :=
      Finset.sum_pair habne
    have hmem : ({a, b} : Finset ℕ) ∈ Erdos939Sums 4 := by
      change ({a, b} : Finset ℕ).card = 4 - 2 ∧
        SetCoprime {a, b} ∧
        Full 4 (∑ s ∈ ({a, b} : Finset ℕ), s) ∧
        (∀ s ∈ ({a, b} : Finset ℕ), 0 < s ∧ Full 4 s)
      refine ⟨?_, (setCoprime_pair_iff a b).mpr hab, ?_, ?_⟩
      · simpa using Finset.card_pair habne
      · simpa [hsum_eq, hEq] using hfc
      · intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact ⟨ha, hfa⟩
        · exact ⟨hb, hfb⟩
    rw [hempty] at hmem
    simp at hmem

/-- The primary target refutes the universal open Erdős-939 statement. -/
theorem fourFull_implies_erdos939_disproof :
    Target_JSP000780_FourFull → Target_Erdos939_Disproof := by
  intro h
  have hempty : Target_Erdos939_r4_Empty :=
    (fourFull_iff_erdos939_r4_empty).mp h
  change ¬ ∀ r ≥ 4, (Erdos939Sums r).Nonempty
  intro hAll
  have h4 : (Erdos939Sums 4).Nonempty := hAll 4 (by decide)
  change Erdos939Sums 4 = ∅ at hempty
  rw [hempty] at h4
  simp at h4

#print axioms setCoprime_pair_iff
#print axioms full_mono
#print axioms not_full_four_two
#print axioms fourFull_implies_higherPowerful
#print axioms fourFull_iff_erdos939_r4_empty
#print axioms fourFull_implies_erdos939_disproof

end JSP000780.Targets
