module
public import Erdos939.Mask50D3_35_0
public import Erdos939.Mask50D3_35_1
public import Erdos939.Mask50D3_35_2
public import Erdos939.Mask50D3_35_3
public import Erdos939.Mask50D3_35_4
public import Erdos939.Mask50D3_35_5
public import Erdos939.Mask50D3_35_6

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_3_35 : diffRows m50ev2 m50O3.values m50O35.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD3_35_0, m50rD3_35_1, m50rD3_35_2, m50rD3_35_3, m50rD3_35_4, m50rD3_35_5, m50rD3_35_6].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket35 [m50rD3_35_0, m50rD3_35_1, m50rD3_35_2, m50rD3_35_3, m50rD3_35_4, m50rD3_35_5, m50rD3_35_6] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m50hD3_35_0
  · exact m50hD3_35_1
  · exact m50hD3_35_2
  · exact m50hD3_35_3
  · exact m50hD3_35_4
  · exact m50hD3_35_5
  · exact m50hD3_35_6
end JSP000780.Finite
