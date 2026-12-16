import Mask50D1_17_0
import Mask50D1_17_1
import Mask50D1_17_2
import Mask50D1_17_3
import Mask50D1_17_4
import Mask50D1_17_5
import Mask50D1_17_6
import Mask50D1_17_7
import Mask50D1_17_8
import Mask50D1_17_9
import Mask50D1_17_10
import Mask50D1_17_11
import Mask50D1_17_12
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_1_17 : diffRows m50ev1 m50O1.values m50O17.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD1_17_0, m50rD1_17_1, m50rD1_17_2, m50rD1_17_3, m50rD1_17_4, m50rD1_17_5, m50rD1_17_6, m50rD1_17_7, m50rD1_17_8, m50rD1_17_9, m50rD1_17_10, m50rD1_17_11, m50rD1_17_12].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket17 [m50rD1_17_0, m50rD1_17_1, m50rD1_17_2, m50rD1_17_3, m50rD1_17_4, m50rD1_17_5, m50rD1_17_6, m50rD1_17_7, m50rD1_17_8, m50rD1_17_9, m50rD1_17_10, m50rD1_17_11, m50rD1_17_12] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m50hD1_17_0
  · exact m50hD1_17_1
  · exact m50hD1_17_2
  · exact m50hD1_17_3
  · exact m50hD1_17_4
  · exact m50hD1_17_5
  · exact m50hD1_17_6
  · exact m50hD1_17_7
  · exact m50hD1_17_8
  · exact m50hD1_17_9
  · exact m50hD1_17_10
  · exact m50hD1_17_11
  · exact m50hD1_17_12
end JSP000780.Finite
