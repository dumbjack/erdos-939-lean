module
public import Erdos939.Mask50S25_39_0
public import Erdos939.Mask50S25_39_1
public import Erdos939.Mask50S25_39_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50s_25_39 : sumRows m50ev1 m50O25.values m50O39.values = true := by
  refine sumRows_of_sublist_eq (as' := [m50rS25_39_0, m50rS25_39_1, m50rS25_39_2].flatMap (List.map Prod.fst)) (by decide) ?_
  refine sumRows_of_cert_chunks (by decide) m50bucket39 [m50rS25_39_0, m50rS25_39_1, m50rS25_39_2] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact m50hS25_39_0
  · exact m50hS25_39_1
  · exact m50hS25_39_2
end JSP000780.Finite
