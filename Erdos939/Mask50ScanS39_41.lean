module
public import Erdos939.Mask50S41_39_0

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50s_41_39 : sumRows m50ev2 m50O41.values m50O39.values = true := by
  refine sumRows_of_sublist_eq (as' := [m50rS41_39_0].flatMap (List.map Prod.fst)) (by decide) ?_
  refine sumRows_of_cert_chunks (by decide) m50bucket39 [m50rS41_39_0] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; exact m50hS41_39_0
end JSP000780.Finite
