module
public import Erdos939.Mask50D15_31_0
public import Erdos939.Mask50D15_31_1
public import Erdos939.Mask50D15_31_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_15_31 : diffRows m50ev1 m50O15.values m50O31.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD15_31_0, m50rD15_31_1, m50rD15_31_2].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket31 [m50rD15_31_0, m50rD15_31_1, m50rD15_31_2] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact m50hD15_31_0
  · exact m50hD15_31_1
  · exact m50hD15_31_2
end JSP000780.Finite
