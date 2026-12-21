module
public import Erdos939.Mask50D3_19_0
public import Erdos939.Mask50D3_19_1
public import Erdos939.Mask50D3_19_2
public import Erdos939.Mask50D3_19_3
public import Erdos939.Mask50D3_19_4
public import Erdos939.Mask50D3_19_5
public import Erdos939.Mask50D3_19_6

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50d_3_19 : diffRows m50ev1 m50O3.values m50O19.values = true := by
  refine diffRows_of_sublist_eq (as' := [m50rD3_19_0, m50rD3_19_1, m50rD3_19_2, m50rD3_19_3, m50rD3_19_4, m50rD3_19_5, m50rD3_19_6].flatMap (List.map Prod.fst)) (by decide) ?_
  refine diffRows_of_cert_chunks (by decide) m50bucket19 [m50rD3_19_0, m50rD3_19_1, m50rD3_19_2, m50rD3_19_3, m50rD3_19_4, m50rD3_19_5, m50rD3_19_6] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact m50hD3_19_0
  · exact m50hD3_19_1
  · exact m50hD3_19_2
  · exact m50hD3_19_3
  · exact m50hD3_19_4
  · exact m50hD3_19_5
  · exact m50hD3_19_6
end JSP000780.Finite
