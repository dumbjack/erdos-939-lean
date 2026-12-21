module
public import Erdos939.TargetBridgesR3
public import OAI.NumberTheory.Beal.PrimitiveSum

@[expose] public section

namespace JSP000780.Targets

/-- The target's `Full` predicate is definitionally identical to the exact
`OAI.NumberTheory.Beal.Full` definition at openai/math commit d8a83e95. -/
theorem full_iff_oai_full (k n : ℕ) :
    Full k n ↔ OAI.NumberTheory.Beal.Full k n := Iff.rfl

/-- Reuse the exact upstream monotonicity lemma through the definitional
equality of the two `Full` predicates. -/
theorem full_mono_via_oai {m k n : ℕ} (h : Full k n) (hmk : m ≤ k) :
    Full m n :=
  OAI.NumberTheory.Beal.Full.mono h hmk

/-- The higher-powerful extension can be assembled directly with the
upstream `Full.mono` theorem rather than a second local monotonicity proof. -/
theorem fourFull_implies_higherPowerful_via_oai :
    Target_JSP000780_FourFull → Target_JSP000780_HigherPowerful := by
  intro h r hr a b c ha hb hc hab hfa hfb hfc
  exact h a b c ha hb hc hab
    (full_mono_via_oai hfa hr)
    (full_mono_via_oai hfb hr)
    (full_mono_via_oai hfc hr)

/-- The local field-level predicate is equivalent to the actual upstream
`OAI.NumberTheory.Beal.PrimitiveSum` structure, field for field. -/
theorem oai_primitiveSum_iff_shape {a b c : ℕ} :
    OAI.NumberTheory.Beal.PrimitiveSum a b c ↔ OAI_PrimitiveSumShape a b c := by
  constructor
  · intro h
    exact ⟨h.a_pos, h.b_pos, h.c_pos, h.ab, h.bc, h.ac, h.eqn⟩
  · rintro ⟨ha, hb, hc, hab, hbc, hac, heq⟩
    exact ⟨ha, hb, hc, hab, hbc, hac, heq⟩

/-- The primary target is exactly the nonexistence of the upstream OAI
primitive-sum witness with all three entries 4-full. -/
theorem fourFull_iff_no_oai_primitiveSum :
    Target_JSP000780_FourFull ↔
      ¬ ∃ a b c : ℕ,
        OAI.NumberTheory.Beal.PrimitiveSum a b c ∧
          OAI.NumberTheory.Beal.Full 4 a ∧
          OAI.NumberTheory.Beal.Full 4 b ∧
          OAI.NumberTheory.Beal.Full 4 c := by
  constructor
  · intro hTarget hWitness
    rcases hWitness with ⟨a, b, c, hPS, hfa, hfb, hfc⟩
    exact fourFull_excludes_primitiveSumShape hTarget
      (oai_primitiveSum_iff_shape.mp hPS)
      ((full_iff_oai_full 4 a).mpr hfa)
      ((full_iff_oai_full 4 b).mpr hfb)
      ((full_iff_oai_full 4 c).mpr hfc)
  · intro hNo a b c ha hb hc hab hfa hfb hfc heq
    apply hNo
    rcases coprime_sum_pairwise hab heq with ⟨hab', hbc, hac⟩
    refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
    · exact ⟨ha, hb, hc, hab', hbc, hac, Or.inr (Or.inr heq.symm)⟩
    · exact (full_iff_oai_full 4 a).mp hfa
    · exact (full_iff_oai_full 4 b).mp hfb
    · exact (full_iff_oai_full 4 c).mp hfc

#print axioms full_iff_oai_full
#print axioms full_mono_via_oai
#print axioms fourFull_implies_higherPowerful_via_oai
#print axioms oai_primitiveSum_iff_shape
#print axioms fourFull_iff_no_oai_primitiveSum

end JSP000780.Targets
