module
public import Erdos939.Mask50S5_27_0
public import Erdos939.Mask50S5_27_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50s_5_27 : sumRows m50ev2 m50O5.values m50O27.values = true := by
  refine sumRows_of_sublist_eq (as' := [m50rS5_27_0, m50rS5_27_1].flatMap (List.map Prod.fst)) (by decide) ?_
  refine sumRows_of_cert_chunks (by decide) m50bucket27 [m50rS5_27_0, m50rS5_27_1] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact m50hS5_27_0
  · exact m50hS5_27_1
end JSP000780.Finite
