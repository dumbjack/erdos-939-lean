module
public import Erdos939.Mask50S35_13_0

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50s_35_13 : sumRows m50ev0 m50O35.values m50O13.values = true := by
  refine sumRows_of_sublist_eq (as' := [m50rS35_13_0].flatMap (List.map Prod.fst)) (by decide) ?_
  refine sumRows_of_cert_chunks (by decide) m50bucket13 [m50rS35_13_0] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; exact m50hS35_13_0
end JSP000780.Finite
