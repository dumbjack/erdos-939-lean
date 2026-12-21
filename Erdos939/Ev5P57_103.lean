module
public import Erdos939.Ev5OT3
public import Erdos939.Ev5C57_103_0
public import Erdos939.Ev5C57_103_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_57_103_raw : sumPairsOK ev5cv1 ev5O103.values ev5O57.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket57 rfl [ev5cr_57_103_0, ev5cr_57_103_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev5ch_57_103_0
  · exact ev5ch_57_103_1
theorem ev5p_57_103 : sumPairsOK ev5cv1 ev5O57.values ev5O103.values := sumPairsOK_comm ev5p_57_103_raw
end JSP000780.Finite
