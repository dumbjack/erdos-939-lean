module
public import Erdos939.Mask50D11_27_0

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_11_27 : diffRows m50ev1 m50O11.values m50O27.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD11_27_0].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket27 [m50rD11_27_0] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; exact m50hD11_27_0
end JSP000780.Finite
