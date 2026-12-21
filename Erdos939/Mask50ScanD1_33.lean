module
public import Erdos939.Mask50D1_33_0
public import Erdos939.Mask50D1_33_1
public import Erdos939.Mask50D1_33_2
public import Erdos939.Mask50D1_33_3
public import Erdos939.Mask50D1_33_4
public import Erdos939.Mask50D1_33_5
public import Erdos939.Mask50D1_33_6
public import Erdos939.Mask50D1_33_7
public import Erdos939.Mask50D1_33_8
public import Erdos939.Mask50D1_33_9
public import Erdos939.Mask50D1_33_10
public import Erdos939.Mask50D1_33_11
public import Erdos939.Mask50D1_33_12

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_1_33 : diffRows m50ev2 m50O1.values m50O33.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD1_33_0, m50rD1_33_1, m50rD1_33_2, m50rD1_33_3, m50rD1_33_4, m50rD1_33_5, m50rD1_33_6, m50rD1_33_7, m50rD1_33_8, m50rD1_33_9, m50rD1_33_10, m50rD1_33_11, m50rD1_33_12].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket33 [m50rD1_33_0, m50rD1_33_1, m50rD1_33_2, m50rD1_33_3, m50rD1_33_4, m50rD1_33_5, m50rD1_33_6, m50rD1_33_7, m50rD1_33_8, m50rD1_33_9, m50rD1_33_10, m50rD1_33_11, m50rD1_33_12] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m50hD1_33_0
  · exact m50hD1_33_1
  · exact m50hD1_33_2
  · exact m50hD1_33_3
  · exact m50hD1_33_4
  · exact m50hD1_33_5
  · exact m50hD1_33_6
  · exact m50hD1_33_7
  · exact m50hD1_33_8
  · exact m50hD1_33_9
  · exact m50hD1_33_10
  · exact m50hD1_33_11
  · exact m50hD1_33_12
end JSP000780.Finite
