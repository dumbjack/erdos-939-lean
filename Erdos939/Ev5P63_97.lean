module
public import Erdos939.Ev5OT1
public import Erdos939.Ev5C63_97_0
public import Erdos939.Ev5C63_97_1
public import Erdos939.Ev5C63_97_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_63_97_raw : sumPairsOK ev5cv1 ev5O63.values ev5O97.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket97 (by decide) [ev5cr_63_97_0, ev5cr_63_97_1, ev5cr_63_97_2] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ev5ch_63_97_0
  · exact ev5ch_63_97_1
  · exact ev5ch_63_97_2
theorem ev5p_63_97 : sumPairsOK ev5cv1 ev5O63.values ev5O97.values := ev5p_63_97_raw
end JSP000780.Finite
