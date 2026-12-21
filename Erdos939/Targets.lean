module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section


/-!
# JSP-000780 Target Specification (DRAFT — Pending T-780-TARGET-lock Audit)


Problem: JSP-000780 (Sun Prize Catalog) / Erdős Problem #939 (r ≥ 4 additive triples).
"Can higher-powerful integers satisfying the required coprimality conditions obey
an additive relation in which one is the sum of the other two?"


This file defines pure mathematical specifications (`Prop`) ONLY.
It imports NO proof modules, contains NO `sorry` theorems, and claims NO proof.
`T-780-TARGET-lock` must compile this file under pinned Lean 4.34.1 / Mathlib d13f23b7,
verify exact equivalence with `OAI.NumberTheory.Beal.Full` and `FormalConjectures/ErdosProblems/939.lean`,
and freeze the audited target before downstream promotion to `Verified/`.
-/


namespace JSP000780.Targets


/-- A natural number `n` is `k`-full (`k`-powerful) if every prime divisor `p ∣ n`
occurs with multiplicity at least `k`. This is definitionally identical to
`OAI.NumberTheory.Beal.Full`; on positive inputs it is equivalent to the
prime-factor-divisibility definition `Nat.Full` used by FormalConjectures. The
positivity qualification matters at `n = 0`. -/
def Full (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → k ≤ n.factorization p


/-- Coprimality of a finite set of natural numbers (gcd of all elements is 1),
matching `Finset.Coprime` in `FormalConjectures/ErdosProblems/939.lean`. -/
def SetCoprime (S : Finset ℕ) : Prop :=
  S.gcd id = 1


/-- Target-side encoding of `Erdos939.Erdos939Sums` from
`FormalConjectures/ErdosProblems/939.lean`. Its exact `r = 4` equivalence is
proved in `TargetSourceAdapters.lean`, using positivity to reconcile the two
source definitions of `Full`. -/
def Erdos939Sums (r : ℕ) : Set (Finset ℕ) :=
  {S : Finset ℕ | S.card = r - 2 ∧ SetCoprime S ∧ Full r (∑ s ∈ S, s) ∧
    ∀ s ∈ S, 0 < s ∧ Full r s}


/-- Primary target (r = 4): No two coprime positive 4-full integers sum to a 4-full integer. -/
def Target_JSP000780_FourFull : Prop :=
  ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c →
    Nat.Coprime a b →
    Full 4 a → Full 4 b → Full 4 c →
    a + b ≠ c


/-- Higher-powerful extension (all r ≥ 4): No two coprime positive r-full integers
sum to an r-full integer. Follows immediately from `Target_JSP000780_FourFull`
via `Full.mono`. -/
def Target_JSP000780_HigherPowerful : Prop :=
  ∀ r : ℕ, 4 ≤ r →
  ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c →
    Nat.Coprime a b →
    Full r a → Full r b → Full r c →
    a + b ≠ c


/-- Equivalent Erdős #939 (r = 4) emptiness statement: `Erdos939Sums 4 = ∅`. -/
def Target_Erdos939_r4_Empty : Prop :=
  Erdos939Sums 4 = ∅


/-- Disproof of the universal Erdős #939 statement `∀ r ≥ 4, (Erdos939Sums r).Nonempty`. -/
def Target_Erdos939_Disproof : Prop :=
  ¬ ∀ r ≥ 4, (Erdos939Sums r).Nonempty


end JSP000780.Targets