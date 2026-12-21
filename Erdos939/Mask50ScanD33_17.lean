module
public import Erdos939.Mask50D33_17_0
public import Erdos939.Mask50D33_17_1
public import Erdos939.Mask50D33_17_2
public import Erdos939.Mask50D33_17_3
public import Erdos939.Mask50D33_17_4
public import Erdos939.Mask50D33_17_5
public import Erdos939.Mask50D33_17_6
public import Erdos939.Mask50D33_17_7

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_33_17 : diffRows m50ev2 m50O33.values m50O17.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD33_17_0, m50rD33_17_1, m50rD33_17_2, m50rD33_17_3, m50rD33_17_4, m50rD33_17_5, m50rD33_17_6, m50rD33_17_7].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket17 [m50rD33_17_0, m50rD33_17_1, m50rD33_17_2, m50rD33_17_3, m50rD33_17_4, m50rD33_17_5, m50rD33_17_6, m50rD33_17_7] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m50hD33_17_0
  · exact m50hD33_17_1
  · exact m50hD33_17_2
  · exact m50hD33_17_3
  · exact m50hD33_17_4
  · exact m50hD33_17_5
  · exact m50hD33_17_6
  · exact m50hD33_17_7
end JSP000780.Finite
