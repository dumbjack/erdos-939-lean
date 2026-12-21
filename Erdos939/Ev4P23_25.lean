module
public import Erdos939.Ev4OT1
public import Erdos939.Ev4C23_25_0
public import Erdos939.Ev4C23_25_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_23_25_raw : sumPairsOK ev4cv0 ev4O23.values ev4O25.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket25 rfl [ev4cr_23_25_0, ev4cr_23_25_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_23_25_0
  · exact ev4ch_23_25_1
theorem ev4p_23_25 : sumPairsOK ev4cv0 ev4O23.values ev4O25.values := ev4p_23_25_raw
end JSP000780.Finite
