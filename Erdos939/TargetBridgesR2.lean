module
public import Erdos939.TargetBridges

@[expose] public section

namespace JSP000780.Targets

/-- Every positive-exponent full number is nonzero, hence positive in `ℕ`.
The positivity clauses in the target are therefore semantic consequences of
4-fullness, not additional restrictions. -/
theorem full_pos_of_pos_exponent {k n : ℕ} (hk : 0 < k) (h : Full k n) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  have hdiv : 2 ∣ n := by simp [hn0]
  have hbad : k ≤ (0 : ℕ).factorization 2 := by
    simpa [hn0] using h 2 Nat.prime_two hdiv
  simp [Nat.factorization_zero] at hbad
  omega

theorem full_four_pos {n : ℕ} (h : Full 4 n) : 0 < n :=
  full_pos_of_pos_exponent (by decide) h

/-- A version of the primary target without explicit positivity hypotheses.
They are redundant because every 4-full natural number is positive. -/
def Target_JSP000780_FourFull_NoPos : Prop :=
  ∀ a b c : ℕ,
    Nat.Coprime a b →
    Full 4 a → Full 4 b → Full 4 c →
    a + b ≠ c

theorem fourFull_pos_iff_noPos :
    Target_JSP000780_FourFull ↔ Target_JSP000780_FourFull_NoPos := by
  constructor
  · intro h a b c hab hfa hfb hfc
    exact h a b c (full_four_pos hfa) (full_four_pos hfb)
      (full_four_pos hfc) hab hfa hfb hfc
  · intro h a b c ha hb hc hab hfa hfb hfc
    exact h a b c hab hfa hfb hfc

/-- If `a` and `b` are coprime, then the three terms in `a + b = c`
are pairwise coprime. This is the exact pairwise-coprimality bridge used by
`OAI.NumberTheory.Beal.PrimitiveSum`. -/
theorem coprime_sum_pairwise {a b c : ℕ}
    (hab : Nat.Coprime a b) (heq : a + b = c) :
    Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c := by
  subst c
  have hac : Nat.Coprime a (b + a) :=
    (Nat.coprime_add_self_right (m := a) (n := b)).2 hab
  have hcb : Nat.Coprime (a + b) b :=
    (Nat.coprime_add_self_left (m := a) (n := b)).2 hab
  exact ⟨hab, hcb.symm, by simpa [Nat.add_comm] using hac⟩

/-- Conversely, pairwise coprimality of the three terms includes coprimality
of the two summands. Together with `a+b=c`, this identifies the one-pair
hypothesis used in the two-summand target with OAI's three-pair interface. -/
theorem coprime_sum_pairwise_iff {a b c : ℕ} (heq : a + b = c) :
    Nat.Coprime a b ↔
      Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c := by
  constructor
  · intro hab
    exact coprime_sum_pairwise hab heq
  · exact fun h => h.1

/-- Every full input of positive exponent is positive; record the three
positivity facts needed to construct an OAI `PrimitiveSum` witness. -/
theorem full_four_pairwise_data {a b c : ℕ}
    (hab : Nat.Coprime a b) (hfa : Full 4 a) (hfb : Full 4 b)
    (hfc : Full 4 c) (heq : a + b = c) :
    0 < a ∧ 0 < b ∧ 0 < c ∧
      Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c := by
  rcases coprime_sum_pairwise hab heq with ⟨hab', hbc, hac⟩
  exact ⟨full_four_pos hfa, full_four_pos hfb, full_four_pos hfc,
    hab', hbc, hac⟩

#print axioms full_pos_of_pos_exponent
#print axioms full_four_pos
#print axioms fourFull_pos_iff_noPos
#print axioms coprime_sum_pairwise
#print axioms coprime_sum_pairwise_iff
#print axioms full_four_pairwise_data

end JSP000780.Targets
