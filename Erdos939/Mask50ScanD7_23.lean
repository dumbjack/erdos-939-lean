module
public import Erdos939.Mask50D7_23_0
public import Erdos939.Mask50D7_23_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_7_23 : diffRows m50ev1 m50O7.values m50O23.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD7_23_0, m50rD7_23_1].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket23 [m50rD7_23_0, m50rD7_23_1] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact m50hD7_23_0
  · exact m50hD7_23_1
end JSP000780.Finite
