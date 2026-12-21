module
public import Erdos939.Ev4OT3
public import Erdos939.Ev4C51_61_0
public import Erdos939.Ev4C51_61_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_51_61_raw : sumPairsOK ev4cv1 ev4O61.values ev4O51.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket51 (by decide) [ev4cr_51_61_0, ev4cr_51_61_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_51_61_0
  · exact ev4ch_51_61_1
theorem ev4p_51_61 : sumPairsOK ev4cv1 ev4O51.values ev4O61.values := sumPairsOK_comm ev4p_51_61_raw
end JSP000780.Finite
