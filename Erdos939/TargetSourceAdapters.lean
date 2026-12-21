module
public import Erdos939.Targets
public import Erdos939.TargetBridges
public import OAI.NumberTheory.Beal.PrimitiveSum
public import Erdos939.FormalConjecturesForMathlib.Data.Nat.Full
public import Erdos939.FormalConjecturesForMathlib.Data.Nat.Prime.Finset

@[expose] public section

namespace JSP000780.Targets

/-- The target's factorization definition is definitionally identical to
`OAI.NumberTheory.Beal.Full` at openai/math commit d8a83e95. -/
theorem full_iff_oai_full_R1 (k n : ℕ) :
    Full k n ↔ OAI.NumberTheory.Beal.Full k n := Iff.rfl

/-- The target's finite gcd predicate is definitionally identical to the
`Finset.Coprime` helper used by FormalConjectures. -/
theorem setCoprime_iff_formalConjectures (S : Finset ℕ) :
    SetCoprime S ↔ Finset.Coprime S := Iff.rfl

/-- On positive naturals, the factorization-exponent definition used by OAI
is equivalent to the prime-factor-divisibility definition `Nat.Full` used by
FormalConjectures. The positivity hypothesis is essential: `Nat.Full k 0`
is vacuously true, whereas `Full k 0` is false for `k > 0`. -/
theorem full_iff_nat_full_of_pos {k n : ℕ} (hn : 0 < n) :
    Full k n ↔ Nat.Full k n := by
  constructor
  · intro h p hp_mem
    have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hdvd : p ∣ n := (Nat.mem_primeFactors.mp hp_mem).2.1
    have hle : k ≤ n.factorization p := h p hp hdvd
    exact (hp.pow_dvd_iff_le_factorization hn.ne').2 hle
  · intro h p hp hdvd
    have hp_mem : p ∈ n.primeFactors := hp.mem_primeFactors hdvd hn.ne'
    exact (hp.pow_dvd_iff_le_factorization hn.ne').1 (h p hp_mem)

/-- The zero-input discrepancy is real, not a definitional identity. -/
theorem nat_full_zero (k : ℕ) : Nat.Full k 0 := Nat.Full.zero_right k

theorem not_full_zero_of_pos {k : ℕ} (hk : 0 < k) : ¬ Full k 0 := by
  intro h
  have hineq : k ≤ (0 : ℕ).factorization 2 := h 2 Nat.prime_two (dvd_zero 2)
  have hzero : k ≤ 0 := by simpa using hineq
  exact Nat.not_le_of_gt hk hzero

end JSP000780.Targets

namespace Erdos939

/-- Literal source mirror of `Erdos939.Erdos939Sums` in
FormalConjectures/ErdosProblems/939.lean. Its two imported predicates are the
actual source definitions compiled above. -/
def Erdos939Sums (r : ℕ) :=
    {S : Finset ℕ | S.card = r - 2 ∧ S.Coprime ∧ r.Full (∑ s ∈ S, s) ∧
      ∀ s ∈ S, 0 < s ∧ r.Full s}

end Erdos939

namespace JSP000780.Targets

/-- A two-element finite sum of positive naturals is positive. -/
theorem sum_pos_of_card_two {S : Finset ℕ} (hcard : S.card = 2)
    (hpos : ∀ s ∈ S, 0 < s) : 0 < (∑ s ∈ S, s) := by
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, hS⟩
  have ha : 0 < a := hpos a (by rw [hS]; simp)
  rw [hS, Finset.sum_pair hab]
  exact Nat.add_pos_left ha b

/-- At `r = 4`, the target's `Erdos939Sums` is extensionally identical to the
FormalConjectures source definition, including the positive-sum bridge between
`OAI.Full` and `Nat.Full`. -/
theorem erdos939Sums_r4_eq_formalConjectures :
    Erdos939Sums 4 = Erdos939.Erdos939Sums 4 := by
  ext S
  constructor
  · intro hS
    change S.card = 4 - 2 ∧ SetCoprime S ∧ Full 4 (∑ s ∈ S, s) ∧
      (∀ s ∈ S, 0 < s ∧ Full 4 s) at hS
    rcases hS with ⟨hcard, hcop, hsum, hmembers⟩
    have hcard2 : S.card = 2 := by simpa using hcard
    have hsum_pos : 0 < (∑ s ∈ S, s) := sum_pos_of_card_two hcard2 (fun s hs => (hmembers s hs).1)
    have hsum_nat : Nat.Full 4 (∑ s ∈ S, s) :=
      (full_iff_nat_full_of_pos hsum_pos).mp hsum
    have hmembers_nat : ∀ s ∈ S, 0 < s ∧ Nat.Full 4 s := by
      intro s hs
      rcases hmembers s hs with ⟨hpos, hfull⟩
      exact ⟨hpos, (full_iff_nat_full_of_pos hpos).mp hfull⟩
    change S.card = 4 - 2 ∧ Finset.Coprime S ∧ Nat.Full 4 (∑ s ∈ S, s) ∧
      (∀ s ∈ S, 0 < s ∧ Nat.Full 4 s)
    exact ⟨hcard, (setCoprime_iff_formalConjectures S).mp hcop, hsum_nat, hmembers_nat⟩
  · intro hS
    change S.card = 4 - 2 ∧ Finset.Coprime S ∧ Nat.Full 4 (∑ s ∈ S, s) ∧
      (∀ s ∈ S, 0 < s ∧ Nat.Full 4 s) at hS
    rcases hS with ⟨hcard, hcop, hsum, hmembers⟩
    have hcard2 : S.card = 2 := by simpa using hcard
    have hsum_pos : 0 < (∑ s ∈ S, s) := sum_pos_of_card_two hcard2 (fun s hs => (hmembers s hs).1)
    have hsum_oai : Full 4 (∑ s ∈ S, s) :=
      (full_iff_nat_full_of_pos hsum_pos).mpr hsum
    have hmembers_oai : ∀ s ∈ S, 0 < s ∧ Full 4 s := by
      intro s hs
      rcases hmembers s hs with ⟨hpos, hfull⟩
      exact ⟨hpos, (full_iff_nat_full_of_pos hpos).mpr hfull⟩
    change S.card = 4 - 2 ∧ SetCoprime S ∧ Full 4 (∑ s ∈ S, s) ∧
      (∀ s ∈ S, 0 < s ∧ Full 4 s)
    exact ⟨hcard, (setCoprime_iff_formalConjectures S).mpr hcop, hsum_oai, hmembers_oai⟩

/-- The primary target is equivalent to the exact `r=4` FormalConjectures
finite-set emptiness statement. -/
theorem fourFull_iff_formalConjectures_r4_empty :
    Target_JSP000780_FourFull ↔ Erdos939.Erdos939Sums 4 = ∅ := by
  rw [← erdos939Sums_r4_eq_formalConjectures]
  exact fourFull_iff_erdos939_r4_empty

/-- The target refutes the proposition stated by `Erdos939.erdos_939`:
its universal claim already fails at `r = 4`. -/
theorem fourFull_refutes_formalConjectures_erdos939 :
    Target_JSP000780_FourFull →
      ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty) := by
  intro h hAll
  have h4 : (Erdos939.Erdos939Sums 4).Nonempty := hAll 4 (by decide)
  have hempty : Erdos939.Erdos939Sums 4 = ∅ :=
    (fourFull_iff_formalConjectures_r4_empty).mp h
  rw [hempty] at h4
  simp at h4

#print axioms full_iff_oai_full_R1
#print axioms setCoprime_iff_formalConjectures
#print axioms full_iff_nat_full_of_pos
#print axioms not_full_zero_of_pos
#print axioms erdos939Sums_r4_eq_formalConjectures
#print axioms fourFull_iff_formalConjectures_r4_empty
#print axioms fourFull_refutes_formalConjectures_erdos939

end JSP000780.Targets
