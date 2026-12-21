module
public import Erdos939.Ev5OT3
public import Erdos939.Ev5C39_121_0
public import Erdos939.Ev5C39_121_1
public import Erdos939.Ev5C39_121_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_39_121_raw : sumPairsOK ev5cv1 ev5O121.values ev5O39.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket39 rfl [ev5cr_39_121_0, ev5cr_39_121_1, ev5cr_39_121_2] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ev5ch_39_121_0
  · exact ev5ch_39_121_1
  · exact ev5ch_39_121_2
theorem ev5p_39_121 : sumPairsOK ev5cv1 ev5O39.values ev5O121.values := sumPairsOK_comm ev5p_39_121_raw
end JSP000780.Finite
