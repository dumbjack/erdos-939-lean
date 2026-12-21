module
public import Erdos939.Ev4OT1
public import Erdos939.Ev4C29_51_0
public import Erdos939.Ev4C29_51_1
public import Erdos939.Ev4C29_51_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_29_51_raw : sumPairsOK ev4cv2 ev4O29.values ev4O51.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket51 (by decide) [ev4cr_29_51_0, ev4cr_29_51_1, ev4cr_29_51_2] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ev4ch_29_51_0
  · exact ev4ch_29_51_1
  · exact ev4ch_29_51_2
theorem ev4p_29_51 : sumPairsOK ev4cv2 ev4O29.values ev4O51.values := ev4p_29_51_raw
end JSP000780.Finite
