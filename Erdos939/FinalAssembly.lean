module
public import Erdos939.PaperHeightSpecialization
public import Erdos939.TargetSourceAdapters
public import Erdos939.FourFullEnum
public import Erdos939.Mask42

@[expose] public section

namespace JSP000780.Assembly

open JSP000780.Targets
open OAI.NumberTheory.Beal (PrimitiveSum)

theorem target_full_four_productRep {n : ℕ} (h : Full 4 n) :
    JSP000780.Finite.ProductRep n := by
  have he : JSP000780.FourFullEnum.FourFull n := h
  obtain ⟨x, y, z, w, hn, hx, hy, hz, hw, _⟩ :=
    JSP000780.FourFullEnum.fourFull_exists_canonical he
  exact ⟨x, y, z, w, hx, hy, hz, hw, hn⟩

/-- The original fullness and coprimality predicates, in the entire finite range. -/
theorem no_four_full_sum_below_42 {a b c : ℕ} (ha : Full 4 a) (hb : Full 4 b)
    (hc : Full 4 c) (hab : Nat.Coprime a b) (hbound : c < 2^42) : a+b ≠ c :=
  JSP000780.Finite.mask_bounded_product_no_coprime_sum42 a b c
    (target_full_four_productRep ha) (target_full_four_productRep hb)
    (target_full_four_productRep hc) hbound hab

theorem target_four_full_of_height42 (height : FourFullHeight42) : Target_JSP000780_FourFull := by
  intro a b c hapos hbpos hcpos hab ha hb hc heq
  obtain ⟨_, hbc, hac⟩ := coprime_sum_pairwise hab heq
  have hp : PrimitiveSum a b c :=
    ⟨hapos, hbpos, hcpos, hab, hbc, hac, Or.inr (Or.inr heq.symm)⟩
  have hmax := height a b c hp ha hb hc
  have hc42 := (le_max_right b c).trans_lt ((le_max_right a (max b c)).trans_lt hmax)
  exact no_four_full_sum_below_42 ha hb hc hab hc42 heq

/-- The height input is equivalent to final closure, given the finite certificate. -/
theorem height42_iff_target_four_full : FourFullHeight42 ↔ Target_JSP000780_FourFull := by
  refine ⟨target_four_full_of_height42, ?_⟩
  intro target a b c h ha hb hc
  rcases h.eqn with e | e | e
  · exact (target b c a h.b_pos h.c_pos h.a_pos h.bc hb hc ha e.symm).elim
  · exact (target a c b h.a_pos h.c_pos h.b_pos h.ac ha hc hb e.symm).elim
  · exact (target a b c h.a_pos h.b_pos h.c_pos h.ab ha hb hc e.symm).elim

theorem all_original_targets_of_paper_bound (paper : PaperHeightBound) :
    Target_JSP000780_FourFull ∧ Target_JSP000780_HigherPowerful ∧
    Erdos939.Erdos939Sums 4 = ∅ ∧ ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty) := by
  have h := target_four_full_of_height42 (four_full_height_of_paper_bound paper)
  exact ⟨h, fourFull_implies_higherPowerful h,
    fourFull_iff_formalConjectures_r4_empty.mp h, fourFull_refutes_formalConjectures_erdos939 h⟩

end JSP000780.Assembly

#print axioms JSP000780.Assembly.target_full_four_productRep
#print axioms JSP000780.Assembly.no_four_full_sum_below_42
#print axioms JSP000780.Assembly.target_four_full_of_height42
#print axioms JSP000780.Assembly.height42_iff_target_four_full
#print axioms JSP000780.Assembly.all_original_targets_of_paper_bound
