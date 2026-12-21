module
public import Erdos939.Ev4OT0
public import Erdos939.Ev4C3_13_0
public import Erdos939.Ev4C3_13_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_3_13_raw : sumPairsOK ev4cv1 ev4O13.values ev4O3.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket3 (by decide) [ev4cr_3_13_0, ev4cr_3_13_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_3_13_0
  · exact ev4ch_3_13_1
theorem ev4p_3_13 : sumPairsOK ev4cv1 ev4O3.values ev4O13.values := sumPairsOK_comm ev4p_3_13_raw
end JSP000780.Finite
