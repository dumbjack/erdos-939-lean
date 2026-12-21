module
public import Erdos939.Mask50D9_41_0
public import Erdos939.Mask50D9_41_1
public import Erdos939.Mask50D9_41_2
public import Erdos939.Mask50D9_41_3
public import Erdos939.Mask50D9_41_4
public import Erdos939.Mask50D9_41_5

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_9_41 : diffRows m50ev2 m50O9.values m50O41.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD9_41_0, m50rD9_41_1, m50rD9_41_2, m50rD9_41_3, m50rD9_41_4, m50rD9_41_5].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket41 [m50rD9_41_0, m50rD9_41_1, m50rD9_41_2, m50rD9_41_3, m50rD9_41_4, m50rD9_41_5] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact m50hD9_41_0
  · exact m50hD9_41_1
  · exact m50hD9_41_2
  · exact m50hD9_41_3
  · exact m50hD9_41_4
  · exact m50hD9_41_5
end JSP000780.Finite
