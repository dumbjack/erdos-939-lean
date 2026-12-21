module
public import Erdos939.Ev4OT2
public import Erdos939.Ev4C7_41_0
public import Erdos939.Ev4C7_41_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_7_41_raw : sumPairsOK ev4cv0 ev4O41.values ev4O7.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket7 (by decide) [ev4cr_7_41_0, ev4cr_7_41_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_7_41_0
  · exact ev4ch_7_41_1
theorem ev4p_7_41 : sumPairsOK ev4cv0 ev4O7.values ev4O41.values := sumPairsOK_comm ev4p_7_41_raw
end JSP000780.Finite
