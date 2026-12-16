import CovNsL_0
import CovNsL_1
import CovNsL_10
import CovNsL_11
import CovNsL_12
import CovNsL_13
import CovNsL_14
import CovNsL_15
import CovNsL_16
import CovNsL_17
import CovNsL_18
import CovNsL_19
import CovNsL_2
import CovNsL_20
import CovNsL_21
import CovNsL_22
import CovNsL_23
import CovNsL_24
import CovNsL_25
import CovNsL_26
import CovNsL_27
import CovNsL_3
import CovNsL_4
import CovNsL_5
import CovNsL_6
import CovNsL_7
import CovNsL_8
import CovNsL_9
import CovNsX1_0
import CovNsX1_1
import CovNsX1_2
import CovNsX1_3
import CovNsX1_4
import CovNsX1_5
import CovNsX1_6
import CovNsX3_0
import CovNsX3_1
import CovNsX3_2
import CovNsX3_3
import CovNsX5_0
import CovNsX5_1
import CovNsX5_2
import CovNsX7_0
import CovNsX7_1
import CovNsX9_0
import CovNsX9_1
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem nsSm_1 : ∀ y, y ≤ 8001 → (fastOddNS_XY sieveOddB 1789 613 1 y).all oNsOrSq = true := by
  intro y hy
  by_cases h0 : y < 17
  · exact List.all_eq_true.mp hCovNsX1_0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 197
  · exact List.all_eq_true.mp hCovNsX1_1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 1847
  · exact List.all_eq_true.mp hCovNsX1_2 y (List.mem_range'_1.mpr (by omega))
  by_cases h3 : y < 3895
  · exact List.all_eq_true.mp hCovNsX1_3 y (List.mem_range'_1.mpr (by omega))
  by_cases h4 : y < 5943
  · exact List.all_eq_true.mp hCovNsX1_4 y (List.mem_range'_1.mpr (by omega))
  by_cases h5 : y < 7991
  · exact List.all_eq_true.mp hCovNsX1_5 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp hCovNsX1_6 y (List.mem_range'_1.mpr (by omega))
private theorem nsSm_3 : ∀ y, y ≤ 8001 → (fastOddNS_XY sieveOddB 1789 613 3 y).all oNsOrSq = true := by
  intro y hy
  by_cases h0 : y < 361
  · exact List.all_eq_true.mp hCovNsX3_0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 2409
  · exact List.all_eq_true.mp hCovNsX3_1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 4457
  · exact List.all_eq_true.mp hCovNsX3_2 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp hCovNsX3_3 y (List.mem_range'_1.mpr (by omega))
private theorem nsSm_5 : ∀ y, y ≤ 8001 → (fastOddNS_XY sieveOddB 1789 613 5 y).all oNsOrSq = true := by
  intro y hy
  by_cases h0 : y < 2048
  · exact List.all_eq_true.mp hCovNsX5_0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 4096
  · exact List.all_eq_true.mp hCovNsX5_1 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp hCovNsX5_2 y (List.mem_range'_1.mpr (by omega))
private theorem nsSm_7 : ∀ y, y ≤ 8001 → (fastOddNS_XY sieveOddB 1789 613 7 y).all oNsOrSq = true := by
  intro y hy
  by_cases h0 : y < 2048
  · exact List.all_eq_true.mp hCovNsX7_0 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp hCovNsX7_1 y (List.mem_range'_1.mpr (by omega))
private theorem nsSm_9 : ∀ y, y ≤ 8001 → (fastOddNS_XY sieveOddB 1789 613 9 y).all oNsOrSq = true := by
  intro y hy
  by_cases h0 : y < 2048
  · exact List.all_eq_true.mp hCovNsX9_0 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp hCovNsX9_1 y (List.mem_range'_1.mpr (by omega))
private theorem nsSm : ∀ x, x < 10 → x ≤ 75673 → x % 2 = 1 → ∀ y, y ≤ 8001 → y % 2 = 1 → (fastOddNS_XY sieveOddB 1789 613 x y).all oNsOrSq = true := by
  intro x ht _ hxo y hy _
  have hxc : x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9 := by omega
  rcases hxc with rfl | rfl | rfl | rfl | rfl
  · exact nsSm_1 y hy
  · exact nsSm_3 y hy
  · exact nsSm_5 y hy
  · exact nsSm_7 y hy
  · exact nsSm_9 y hy
private theorem nsLg : ∀ x, 10 ≤ x → x ≤ 75673 → x % 2 = 1 → (fastOddNS_At sieveOddB 8001 1789 613 x).all oNsOrSq = true := by
  intro x ht hx _
  by_cases h0 : x < 15
  · exact List.all_eq_true.mp hCovNsL_0 x (List.mem_range'_1.mpr (by omega))
  by_cases h1 : x < 21
  · exact List.all_eq_true.mp hCovNsL_1 x (List.mem_range'_1.mpr (by omega))
  by_cases h2 : x < 29
  · exact List.all_eq_true.mp hCovNsL_2 x (List.mem_range'_1.mpr (by omega))
  by_cases h3 : x < 39
  · exact List.all_eq_true.mp hCovNsL_3 x (List.mem_range'_1.mpr (by omega))
  by_cases h4 : x < 53
  · exact List.all_eq_true.mp hCovNsL_4 x (List.mem_range'_1.mpr (by omega))
  by_cases h5 : x < 73
  · exact List.all_eq_true.mp hCovNsL_5 x (List.mem_range'_1.mpr (by omega))
  by_cases h6 : x < 99
  · exact List.all_eq_true.mp hCovNsL_6 x (List.mem_range'_1.mpr (by omega))
  by_cases h7 : x < 135
  · exact List.all_eq_true.mp hCovNsL_7 x (List.mem_range'_1.mpr (by omega))
  by_cases h8 : x < 183
  · exact List.all_eq_true.mp hCovNsL_8 x (List.mem_range'_1.mpr (by omega))
  by_cases h9 : x < 247
  · exact List.all_eq_true.mp hCovNsL_9 x (List.mem_range'_1.mpr (by omega))
  by_cases h10 : x < 333
  · exact List.all_eq_true.mp hCovNsL_10 x (List.mem_range'_1.mpr (by omega))
  by_cases h11 : x < 449
  · exact List.all_eq_true.mp hCovNsL_11 x (List.mem_range'_1.mpr (by omega))
  by_cases h12 : x < 603
  · exact List.all_eq_true.mp hCovNsL_12 x (List.mem_range'_1.mpr (by omega))
  by_cases h13 : x < 815
  · exact List.all_eq_true.mp hCovNsL_13 x (List.mem_range'_1.mpr (by omega))
  by_cases h14 : x < 1099
  · exact List.all_eq_true.mp hCovNsL_14 x (List.mem_range'_1.mpr (by omega))
  by_cases h15 : x < 1495
  · exact List.all_eq_true.mp hCovNsL_15 x (List.mem_range'_1.mpr (by omega))
  by_cases h16 : x < 2037
  · exact List.all_eq_true.mp hCovNsL_16 x (List.mem_range'_1.mpr (by omega))
  by_cases h17 : x < 2811
  · exact List.all_eq_true.mp hCovNsL_17 x (List.mem_range'_1.mpr (by omega))
  by_cases h18 : x < 3959
  · exact List.all_eq_true.mp hCovNsL_18 x (List.mem_range'_1.mpr (by omega))
  by_cases h19 : x < 5843
  · exact List.all_eq_true.mp hCovNsL_19 x (List.mem_range'_1.mpr (by omega))
  by_cases h20 : x < 7891
  · exact List.all_eq_true.mp hCovNsL_20 x (List.mem_range'_1.mpr (by omega))
  by_cases h21 : x < 9939
  · exact List.all_eq_true.mp hCovNsL_21 x (List.mem_range'_1.mpr (by omega))
  by_cases h22 : x < 11987
  · exact List.all_eq_true.mp hCovNsL_22 x (List.mem_range'_1.mpr (by omega))
  by_cases h23 : x < 14035
  · exact List.all_eq_true.mp hCovNsL_23 x (List.mem_range'_1.mpr (by omega))
  by_cases h24 : x < 16083
  · exact List.all_eq_true.mp hCovNsL_24 x (List.mem_range'_1.mpr (by omega))
  by_cases h25 : x < 18131
  · exact List.all_eq_true.mp hCovNsL_25 x (List.mem_range'_1.mpr (by omega))
  by_cases h26 : x < 20179
  · exact List.all_eq_true.mp hCovNsL_26 x (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp hCovNsL_27 x (List.mem_range'_1.mpr (by omega))
theorem oddNsComplete : ∀ n, ProductRep n → n % 2 = 1 → n < sieveOddB → (¬ ∃ s, n = s ^ 2) → (oNsAll (n % 240)).has n = true :=
  fun n hp ho hlt hns => oNsOrSq_sound (fast_cover_odd_ns_pred (T := 10) (B4 := 75673) (B5 := 8001) (B6 := 1789) (B7 := 613) (by decide) (by decide) (by decide) (by decide) nsSm nsLg n hp ho hlt hns) hns
end JSP000780.Finite
