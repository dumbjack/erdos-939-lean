module
public import Erdos939.Mask50D37_37_0

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_37_37 : diffRows m50ev0 m50O37.values m50O37.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD37_37_0].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket37 [m50rD37_37_0] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; exact m50hD37_37_0
end JSP000780.Finite
