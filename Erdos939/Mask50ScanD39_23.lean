module
public import Erdos939.Mask50D39_23_0
public import Erdos939.Mask50D39_23_1
public import Erdos939.Mask50D39_23_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_39_23 : diffRows m50ev2 m50O39.values m50O23.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD39_23_0, m50rD39_23_1, m50rD39_23_2].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket23 [m50rD39_23_0, m50rD39_23_1, m50rD39_23_2] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact m50hD39_23_0
  · exact m50hD39_23_1
  · exact m50hD39_23_2
end JSP000780.Finite
