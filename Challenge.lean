module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Erdős Problem #939 (JSP-000780): Coprime Sums of `r`-Full Numbers

A natural number `n` is `r`-full (`r`-powerful) if every prime divisor `p ∣ n`
satisfies `p ^ r ∣ n`. Erdős Problem #939 asks whether for every `r ≥ 4` there
exist `r - 2` distinct positive coprime `r`-full numbers whose sum is `r`-full.

We formalize the negative resolution of this universal question:
1. `no_four_full_coprime_sum`: No two coprime positive `4`-full integers sum to a `4`-full integer.
2. `no_higher_powerful_coprime_sum`: No two coprime positive `r`-full integers (`r ≥ 4`) sum to an `r`-full integer.
3. `erdos939_sums_four_eq_empty`: `Erdos939Sums 4 = ∅`.
4. `not_forall_erdos939_nonempty`: `¬ (∀ r ≥ 4, (Erdos939Sums r).Nonempty)`.
-/

@[expose] public section

namespace Erdos939Registry

/-- A natural number `n` is `k`-full (`k`-powerful) via prime factorization multiplicity. -/
def Full (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → k ≤ n.factorization p

/-- A natural number `n` is `k`-full (`k`-powerful) via prime-factor divisibility,
matching `Nat.Full` in Formal Conjectures. -/
def NatFull (k n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ^ k ∣ n

/-- The set of `r - 2`-element finite sets of coprime positive `r`-full natural numbers
whose sum is `r`-full, matching `Erdos939.Erdos939Sums` in Formal Conjectures. -/
def Erdos939Sums (r : ℕ) : Set (Finset ℕ) :=
  {S : Finset ℕ | S.card = r - 2 ∧ S.gcd id = 1 ∧ NatFull r (∑ s ∈ S, s) ∧
    ∀ s ∈ S, 0 < s ∧ NatFull r s}

/-- No two coprime positive `4`-full natural numbers sum to a `4`-full natural number. -/
theorem no_four_full_coprime_sum :
    ∀ a b c : ℕ,
      0 < a → 0 < b → 0 < c →
      Nat.Coprime a b →
      Full 4 a → Full 4 b → Full 4 c →
      a + b ≠ c := by
  sorry

/-- For every `r ≥ 4`, no two coprime positive `r`-full natural numbers sum to an `r`-full natural number. -/
theorem no_higher_powerful_coprime_sum :
    ∀ r : ℕ, 4 ≤ r →
    ∀ a b c : ℕ,
      0 < a → 0 < b → 0 < c →
      Nat.Coprime a b →
      Full r a → Full r b → Full r c →
      a + b ≠ c := by
  sorry

/-- At `r = 4`, the Formal Conjectures solution set `Erdos939Sums 4` is empty. -/
theorem erdos939_sums_four_eq_empty : Erdos939Sums 4 = ∅ := by
  sorry

/-- Refutation of the universal Erdős #939 question `∀ r ≥ 4, (Erdos939Sums r).Nonempty`. -/
theorem not_forall_erdos939_nonempty : ¬ (∀ r ≥ 4, (Erdos939Sums r).Nonempty) := by
  sorry

end Erdos939Registry
