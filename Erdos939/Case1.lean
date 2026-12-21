module
public import Erdos939.Case1Base
public import Erdos939.Case1C_0
public import Erdos939.Case1C_1
public import Erdos939.Case1C_2
public import Erdos939.Case1C_3
public import Erdos939.Case1C_4
public import Erdos939.Case1C_5
public import Erdos939.Case1C_6
public import Erdos939.Case1C_7
public import Erdos939.Case1C_8
public import Erdos939.Case1C_9
public import Erdos939.Case1C_10
public import Erdos939.Case1C_11
public import Erdos939.Case1C_12
public import Erdos939.Case1C_13
public import Erdos939.Case1C_14
public import Erdos939.Case1C_15
public import Erdos939.Case1C_16
public import Erdos939.Case1C_17
public import Erdos939.Case1C_18
public import Erdos939.Case1C_19
public import Erdos939.Case1C_20
public import Erdos939.Case1C_21
public import Erdos939.Case1C_22
public import Erdos939.Case1C_23
public import Erdos939.Case1C_24
public import Erdos939.Case1C_25
public import Erdos939.Case1C_26
public import Erdos939.Case1C_27

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hCase1 : ∀ u e, u ∈ uSm1.values → e ∈ eCase1.values → cSqRoots.has (u + e) = true → u.gcd e = 1 → absDiff u e % 5 = 0 ∧ absDiff u e % 25 ≠ 0 := by
  intro u e hu he hX hg
  refine case1_no_sum_of_chunks (by decide) hBmE1 [rowsC1_0,rowsC1_1,rowsC1_2,rowsC1_3,rowsC1_4,rowsC1_5,rowsC1_6,rowsC1_7,rowsC1_8,rowsC1_9,rowsC1_10,rowsC1_11,rowsC1_12,rowsC1_13,rowsC1_14,rowsC1_15,rowsC1_16,rowsC1_17,rowsC1_18,rowsC1_19,rowsC1_20,rowsC1_21,rowsC1_22,rowsC1_23,rowsC1_24,rowsC1_25,rowsC1_26,rowsC1_27] ?_ (by decide) hu he (mem_to_masked_single hEmC1 hX hX) hg
  intro ch hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hRowsC1_0
  · exact hRowsC1_1
  · exact hRowsC1_2
  · exact hRowsC1_3
  · exact hRowsC1_4
  · exact hRowsC1_5
  · exact hRowsC1_6
  · exact hRowsC1_7
  · exact hRowsC1_8
  · exact hRowsC1_9
  · exact hRowsC1_10
  · exact hRowsC1_11
  · exact hRowsC1_12
  · exact hRowsC1_13
  · exact hRowsC1_14
  · exact hRowsC1_15
  · exact hRowsC1_16
  · exact hRowsC1_17
  · exact hRowsC1_18
  · exact hRowsC1_19
  · exact hRowsC1_20
  · exact hRowsC1_21
  · exact hRowsC1_22
  · exact hRowsC1_23
  · exact hRowsC1_24
  · exact hRowsC1_25
  · exact hRowsC1_26
  · exact hRowsC1_27

end JSP000780.Finite
