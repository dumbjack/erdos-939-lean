module
public import Erdos939.Mask50D33_1_0
public import Erdos939.Mask50D33_1_1
public import Erdos939.Mask50D33_1_2
public import Erdos939.Mask50D33_1_3
public import Erdos939.Mask50D33_1_4
public import Erdos939.Mask50D33_1_5
public import Erdos939.Mask50D33_1_6
public import Erdos939.Mask50D33_1_7
public import Erdos939.Mask50D33_1_8
public import Erdos939.Mask50D33_1_9
public import Erdos939.Mask50D33_1_10
public import Erdos939.Mask50D33_1_11
public import Erdos939.Mask50D33_1_12

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_33_1 : diffRows m50ev1 m50O33.values m50O1.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD33_1_0, m50rD33_1_1, m50rD33_1_2, m50rD33_1_3, m50rD33_1_4, m50rD33_1_5, m50rD33_1_6, m50rD33_1_7, m50rD33_1_8, m50rD33_1_9, m50rD33_1_10, m50rD33_1_11, m50rD33_1_12].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket1 [m50rD33_1_0, m50rD33_1_1, m50rD33_1_2, m50rD33_1_3, m50rD33_1_4, m50rD33_1_5, m50rD33_1_6, m50rD33_1_7, m50rD33_1_8, m50rD33_1_9, m50rD33_1_10, m50rD33_1_11, m50rD33_1_12] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m50hD33_1_0
  · exact m50hD33_1_1
  · exact m50hD33_1_2
  · exact m50hD33_1_3
  · exact m50hD33_1_4
  · exact m50hD33_1_5
  · exact m50hD33_1_6
  · exact m50hD33_1_7
  · exact m50hD33_1_8
  · exact m50hD33_1_9
  · exact m50hD33_1_10
  · exact m50hD33_1_11
  · exact m50hD33_1_12
end JSP000780.Finite
