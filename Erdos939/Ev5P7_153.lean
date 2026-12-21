module
public import Erdos939.Ev5OT0
public import Erdos939.Ev5C7_153_0
public import Erdos939.Ev5C7_153_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_7_153_raw : sumPairsOK ev5cv1 ev5O7.values ev5O153.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket153 rfl [ev5cr_7_153_0, ev5cr_7_153_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev5ch_7_153_0
  · exact ev5ch_7_153_1
theorem ev5p_7_153 : sumPairsOK ev5cv1 ev5O7.values ev5O153.values := ev5p_7_153_raw
end JSP000780.Finite
