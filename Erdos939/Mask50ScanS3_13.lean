module
public import Erdos939.Mask50S13_3_0

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50s_13_3 : sumRows m50ev1 m50O13.values m50O3.values = true := by
  refine sumRows_of_sublist_eq (as' := [m50rS13_3_0].flatMap (List.map Prod.fst)) (by decide) ?_
  refine sumRows_of_cert_chunks (by decide) m50bucket3 [m50rS13_3_0] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; exact m50hS13_3_0
end JSP000780.Finite
