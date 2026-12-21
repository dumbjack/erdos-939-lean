module
public import Erdos939.Mask50D31_47_0

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_31_47 : diffRows m50ev1 m50O31.values m50O47.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD31_47_0].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket47 [m50rD31_47_0] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; exact m50hD31_47_0
end JSP000780.Finite
