module
public import Erdos939.FamN_23
public import Erdos939.FamN_24
public import Erdos939.FamN_25
public import Erdos939.FamN_26
public import Erdos939.FamN_27
public import Erdos939.FamN_28
public import Erdos939.FamN_29
public import Erdos939.FamN_32
public import Erdos939.FamN_34
public import Erdos939.FamS_0
public import Erdos939.FamS_1
public import Erdos939.FamS_10
public import Erdos939.FamS_11
public import Erdos939.FamS_12
public import Erdos939.FamS_13
public import Erdos939.FamS_14
public import Erdos939.FamS_15
public import Erdos939.FamS_16
public import Erdos939.FamS_17
public import Erdos939.FamS_18
public import Erdos939.FamS_19
public import Erdos939.FamS_2
public import Erdos939.FamS_20
public import Erdos939.FamS_21
public import Erdos939.FamS_22
public import Erdos939.FamS_3
public import Erdos939.FamS_30
public import Erdos939.FamS_31
public import Erdos939.FamS_33
public import Erdos939.FamS_4
public import Erdos939.FamS_5
public import Erdos939.FamS_6
public import Erdos939.FamS_7
public import Erdos939.FamS_8
public import Erdos939.FamS_9

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem oddFamiliesComplete {y z w u t xlo xhi x c : Nat}
    (hf : (y, z, w, u, t, xlo, xhi) ∈ sieveOddFamilies)
    (hxlo : xlo ≤ x) (hxhi : x ≤ xhi) (hx_odd : x % 2 = 1)
    (hsf : sieveSqfree271 x = true) (hg : x.gcd (y * z * w * u * t) = 1)
    (hc : c = x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9) :
    (y = 1 ∧ w = 1 ∧ t = 1 ∧ (cSqBand (bandOfC c) (c % 240)).has c = true ∧ cSqRoots.has (x ^ 2 * z ^ 3 * u ^ 4) = true) ∨
    (¬ (y = 1 ∧ w = 1 ∧ t = 1) ∧ (cNsBand (bandOfC c) (c % 240)).has c = true) := by
  simp only [sieveOddFamilies, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hf
  subst hc
  rcases hf with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ·
    by_cases hs0 : (x - 5793) / 2 < 1500
    · have h := oddFamilySqSliceOK_complete hFam_0_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs1 : (x - 5793) / 2 < 3000
    · have h := oddFamilySqSliceOK_complete hFam_0_1500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs2 : (x - 5793) / 2 < 4500
    · have h := oddFamilySqSliceOK_complete hFam_0_3000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs3 : (x - 5793) / 2 < 6000
    · have h := oddFamilySqSliceOK_complete hFam_0_4500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs4 : (x - 5793) / 2 < 7500
    · have h := oddFamilySqSliceOK_complete hFam_0_6000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs5 : (x - 5793) / 2 < 9000
    · have h := oddFamilySqSliceOK_complete hFam_0_7500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs6 : (x - 5793) / 2 < 10500
    · have h := oddFamilySqSliceOK_complete hFam_0_9000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs7 : (x - 5793) / 2 < 12000
    · have h := oddFamilySqSliceOK_complete hFam_0_10500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs8 : (x - 5793) / 2 < 13500
    · have h := oddFamilySqSliceOK_complete hFam_0_12000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs9 : (x - 5793) / 2 < 15000
    · have h := oddFamilySqSliceOK_complete hFam_0_13500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs10 : (x - 5793) / 2 < 16500
    · have h := oddFamilySqSliceOK_complete hFam_0_15000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs11 : (x - 5793) / 2 < 18000
    · have h := oddFamilySqSliceOK_complete hFam_0_16500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs12 : (x - 5793) / 2 < 19500
    · have h := oddFamilySqSliceOK_complete hFam_0_18000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs13 : (x - 5793) / 2 < 21000
    · have h := oddFamilySqSliceOK_complete hFam_0_19500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs14 : (x - 5793) / 2 < 22500
    · have h := oddFamilySqSliceOK_complete hFam_0_21000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs15 : (x - 5793) / 2 < 24000
    · have h := oddFamilySqSliceOK_complete hFam_0_22500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs16 : (x - 5793) / 2 < 25500
    · have h := oddFamilySqSliceOK_complete hFam_0_24000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs17 : (x - 5793) / 2 < 27000
    · have h := oddFamilySqSliceOK_complete hFam_0_25500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs18 : (x - 5793) / 2 < 28500
    · have h := oddFamilySqSliceOK_complete hFam_0_27000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs19 : (x - 5793) / 2 < 30000
    · have h := oddFamilySqSliceOK_complete hFam_0_28500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs20 : (x - 5793) / 2 < 31500
    · have h := oddFamilySqSliceOK_complete hFam_0_30000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs21 : (x - 5793) / 2 < 33000
    · have h := oddFamilySqSliceOK_complete hFam_0_31500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    by_cases hs22 : (x - 5793) / 2 < 34500
    · have h := oddFamilySqSliceOK_complete hFam_0_33000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    have h := oddFamilySqSliceOK_complete hFam_0_34500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
  ·
    by_cases hs0 : (x - 1469) / 2 < 1500
    · exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_1_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
    by_cases hs1 : (x - 1469) / 2 < 3000
    · exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_1_1500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
    by_cases hs2 : (x - 1469) / 2 < 4500
    · exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_1_3000 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_1_4500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    by_cases hs0 : (x - 775) / 2 < 1500
    · exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_2_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_2_1500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_3_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_4_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_5_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_6_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_7_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_8_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_9_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_10_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_11_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_12_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_13_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_14_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_15_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_16_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_17_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_18_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_19_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_20_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_21_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_22_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_23_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_24_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_25_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_26_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_27_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_28_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_29_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_30_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_31_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_32_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_33_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_34_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_35_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_36_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_37_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_38_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_39_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_40_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_41_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_42_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_43_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_44_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_45_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_46_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_47_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_48_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_49_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_50_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_51_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_52_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_53_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_54_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_55_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_56_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_57_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_58_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    by_cases hs0 : (x - 1115) / 2 < 1500
    · have h := oddFamilySqSliceOK_complete hFam_59_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
    have h := oddFamilySqSliceOK_complete hFam_59_1500 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_60_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_61_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_62_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_63_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_64_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    have h := oddFamilySqSliceOK_complete hFam_65_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_66_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    have h := oddFamilySqSliceOK_complete hFam_67_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_68_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    have h := oddFamilySqSliceOK_complete hFam_69_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_70_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_71_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_72_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_73_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_74_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
  ·
    have h := oddFamilySqSliceOK_complete hFam_75_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega); exact Or.inl ⟨rfl, rfl, rfl, h.1, h.2⟩
  ·
    exact Or.inr ⟨by decide, oddFamilyNSSliceOK_complete hFam_76_0 (by decide) hxlo hxhi hx_odd hsf hg (by omega) (by omega)⟩
end JSP000780.Finite
