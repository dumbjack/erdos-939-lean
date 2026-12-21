module
public import Erdos939.Ev4OT1
public import Erdos939.Ev4C31_81_0
public import Erdos939.Ev4C31_81_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_31_81_raw : sumPairsOK ev4cv1 ev4O31.values ev4O81.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket81 (by decide) [ev4cr_31_81_0, ev4cr_31_81_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_31_81_0
  · exact ev4ch_31_81_1
theorem ev4p_31_81 : sumPairsOK ev4cv1 ev4O31.values ev4O81.values := ev4p_31_81_raw
end JSP000780.Finite
