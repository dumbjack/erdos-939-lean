module
public import Erdos939.Ev4OT4
public import Erdos939.Ev4C15_65_0
public import Erdos939.Ev4C15_65_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_15_65_raw : sumPairsOK ev4cv2 ev4O65.values ev4O15.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket15 rfl [ev4cr_15_65_0, ev4cr_15_65_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_15_65_0
  · exact ev4ch_15_65_1
theorem ev4p_15_65 : sumPairsOK ev4cv2 ev4O15.values ev4O65.values := sumPairsOK_comm ev4p_15_65_raw
end JSP000780.Finite
