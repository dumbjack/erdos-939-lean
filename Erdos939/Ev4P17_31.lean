module
public import Erdos939.Ev4OT1
public import Erdos939.Ev4C17_31_0
public import Erdos939.Ev4C17_31_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_17_31_raw : sumPairsOK ev4cv0 ev4O31.values ev4O17.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket17 rfl [ev4cr_17_31_0, ev4cr_17_31_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_17_31_0
  · exact ev4ch_17_31_1
theorem ev4p_17_31 : sumPairsOK ev4cv0 ev4O17.values ev4O31.values := sumPairsOK_comm ev4p_17_31_raw
end JSP000780.Finite
