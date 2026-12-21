module
public import Erdos939.TargetBridgesR2

@[expose] public section

namespace JSP000780.Targets

/-- A local field-level shadow of the `PrimitiveSum` interface in
`OAI.NumberTheory.Beal.PrimitiveSum`: positivity, all three pairwise gcd
conditions, and the disjunction that one summand is the sum of the other two.
The upstream structure remains authoritative; this predicate is only a bridge
while the separately locked OAI cache is being built. -/
def OAI_PrimitiveSumShape (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
    Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧
    (a = b + c ∨ b = a + c ∨ c = a + b)

/-- The two-summand target excludes every orientation of an OAI-style
primitive additive triple. -/
theorem fourFull_excludes_primitiveSumShape
    (hTarget : Target_JSP000780_FourFull)
    {a b c : ℕ} (hShape : OAI_PrimitiveSumShape a b c)
    (hfa : Full 4 a) (hfb : Full 4 b) (hfc : Full 4 c) : False := by
  rcases hShape with ⟨ha, hb, hc, hab, hbc, hac, heq⟩
  rcases heq with habc | hbca | hcab
  · have hnot : b + c ≠ a :=
      hTarget b c a hb hc ha hbc hfb hfc hfa
    exact hnot habc.symm
  · have hnot : a + c ≠ b :=
      hTarget a c b ha hc hb hac hfa hfc hfb
    exact hnot hbca.symm
  · have hnot : a + b ≠ c :=
      hTarget a b c ha hb hc hab hfa hfb hfc
    exact hnot hcab.symm

/-- Exact existential reformulation of the primary target in the shape
consumed by the upstream Beal `PrimitiveSum` interface. -/
theorem fourFull_iff_no_primitiveSumShape :
    Target_JSP000780_FourFull ↔
      ¬ ∃ a b c : ℕ,
        OAI_PrimitiveSumShape a b c ∧
          Full 4 a ∧ Full 4 b ∧ Full 4 c := by
  constructor
  · intro hTarget hWitness
    rcases hWitness with ⟨a, b, c, hShape, hfa, hfb, hfc⟩
    exact fourFull_excludes_primitiveSumShape hTarget hShape hfa hfb hfc
  · intro hNo a b c ha hb hc hab hfa hfb hfc heq
    apply hNo
    refine ⟨a, b, c, ?_, hfa, hfb, hfc⟩
    rcases coprime_sum_pairwise hab heq with ⟨hab', hbc, hac⟩
    exact ⟨ha, hb, hc, hab', hbc, hac, Or.inr (Or.inr heq.symm)⟩

/-- Equal coprime summands force both summands to be `1`, hence their sum
is `2`, which cannot be 4-full. This discharges the Finset distinctness
condition in Erdős 939 without adding it to the original target. -/
theorem no_equal_fourFull_summands {a c : ℕ}
    (hcop : Nat.Coprime a a) (hfc : Full 4 c) (heq : a + a = c) : False := by
  have ha_one : a = 1 := by
    simpa [Nat.Coprime, Nat.gcd_self] using hcop
  have hc_two : c = 2 := by simpa [ha_one] using heq.symm
  exact not_full_four_two (by simpa [hc_two] using hfc)

theorem fourFull_summands_distinct {a b c : ℕ}
    (hab : Nat.Coprime a b) (hfc : Full 4 c) (heq : a + b = c) : a ≠ b := by
  intro habEq
  subst b
  exact no_equal_fourFull_summands (by simpa using hab) hfc heq

/-- The positive hypotheses in the two-summand formulation are redundant;
this existential form is convenient for the height-bound and finite-search
branches. -/
def FourFullCounterexample : Prop :=
  ∃ a b c : ℕ,
    Nat.Coprime a b ∧ Full 4 a ∧ Full 4 b ∧ Full 4 c ∧ a + b = c

theorem fourFull_iff_no_counterexample :
    Target_JSP000780_FourFull_NoPos ↔ ¬ FourFullCounterexample := by
  constructor
  · intro hTarget hWitness
    rcases hWitness with ⟨a, b, c, hab, hfa, hfb, hfc, heq⟩
    exact (hTarget a b c hab hfa hfb hfc) heq
  · intro hNo a b c hab hfa hfb hfc heq
    exact hNo ⟨a, b, c, hab, hfa, hfb, hfc, heq⟩

#print axioms OAI_PrimitiveSumShape
#print axioms fourFull_excludes_primitiveSumShape
#print axioms fourFull_iff_no_primitiveSumShape
#print axioms no_equal_fourFull_summands
#print axioms fourFull_summands_distinct
#print axioms fourFull_iff_no_counterexample

end JSP000780.Targets
