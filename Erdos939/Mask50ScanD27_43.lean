module
public import Erdos939.Mask50D27_43_0
public import Erdos939.Mask50D27_43_1
public import Erdos939.Mask50D27_43_2
public import Erdos939.Mask50D27_43_3
public import Erdos939.Mask50D27_43_4

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_27_43 : diffRows m50ev1 m50O27.values m50O43.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD27_43_0, m50rD27_43_1, m50rD27_43_2, m50rD27_43_3, m50rD27_43_4].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket43 [m50rD27_43_0, m50rD27_43_1, m50rD27_43_2, m50rD27_43_3, m50rD27_43_4] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact m50hD27_43_0
  · exact m50hD27_43_1
  · exact m50hD27_43_2
  · exact m50hD27_43_3
  · exact m50hD27_43_4
end JSP000780.Finite
