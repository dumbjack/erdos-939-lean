module
public import Erdos939.Ev5OT4
public import Erdos939.Ev5C9_151_0
public import Erdos939.Ev5C9_151_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_9_151_raw : sumPairsOK ev5cv1 ev5O151.values ev5O9.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket9 rfl [ev5cr_9_151_0, ev5cr_9_151_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev5ch_9_151_0
  · exact ev5ch_9_151_1
theorem ev5p_9_151 : sumPairsOK ev5cv1 ev5O9.values ev5O151.values := sumPairsOK_comm ev5p_9_151_raw
end JSP000780.Finite
