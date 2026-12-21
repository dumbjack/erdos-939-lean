module
public import Erdos939.Ev4OT0
public import Erdos939.Ev4C7_9_0
public import Erdos939.Ev4C7_9_1
public import Erdos939.Ev4C7_9_2
public import Erdos939.Ev4C7_9_3

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_7_9_raw : sumPairsOK ev4cv1 ev4O7.values ev4O9.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket9 (by decide) [ev4cr_7_9_0, ev4cr_7_9_1, ev4cr_7_9_2, ev4cr_7_9_3] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl
  · exact ev4ch_7_9_0
  · exact ev4ch_7_9_1
  · exact ev4ch_7_9_2
  · exact ev4ch_7_9_3
theorem ev4p_7_9 : sumPairsOK ev4cv1 ev4O7.values ev4O9.values := ev4p_7_9_raw
end JSP000780.Finite
