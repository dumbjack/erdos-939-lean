module
public import Erdos939.Mask50S15_1_0
public import Erdos939.Mask50S15_1_1
public import Erdos939.Mask50S15_1_2
public import Erdos939.Mask50S15_1_3

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50s_15_1 : sumRows m50ev1 m50O15.values m50O1.values = true := by
  refine sumRows_of_sublist_eq (as' := [m50rS15_1_0, m50rS15_1_1, m50rS15_1_2, m50rS15_1_3].flatMap (List.map Prod.fst)) (by decide) ?_
  refine sumRows_of_cert_chunks (by decide) m50bucket1 [m50rS15_1_0, m50rS15_1_1, m50rS15_1_2, m50rS15_1_3] ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact m50hS15_1_0
  · exact m50hS15_1_1
  · exact m50hS15_1_2
  · exact m50hS15_1_3
end JSP000780.Finite
