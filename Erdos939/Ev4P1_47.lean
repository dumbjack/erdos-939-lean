module
public import Erdos939.Ev4OT2
public import Erdos939.Ev4C1_47_0
public import Erdos939.Ev4C1_47_1
public import Erdos939.Ev4C1_47_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_1_47_raw : sumPairsOK ev4cv0 ev4O47.values ev4O1.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket1 (by decide) [ev4cr_1_47_0, ev4cr_1_47_1, ev4cr_1_47_2] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ev4ch_1_47_0
  · exact ev4ch_1_47_1
  · exact ev4ch_1_47_2
theorem ev4p_1_47 : sumPairsOK ev4cv0 ev4O1.values ev4O47.values := sumPairsOK_comm ev4p_1_47_raw
end JSP000780.Finite
