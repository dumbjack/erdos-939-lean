module
public import Erdos939.Ev5OT4
public import Erdos939.Ev5C1_159_0
public import Erdos939.Ev5C1_159_1
public import Erdos939.Ev5C1_159_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_1_159_raw : sumPairsOK ev5cv1 ev5O159.values ev5O1.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket1 (by decide) [ev5cr_1_159_0, ev5cr_1_159_1, ev5cr_1_159_2] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ev5ch_1_159_0
  · exact ev5ch_1_159_1
  · exact ev5ch_1_159_2
theorem ev5p_1_159 : sumPairsOK ev5cv1 ev5O1.values ev5O159.values := sumPairsOK_comm ev5p_1_159_raw
end JSP000780.Finite
