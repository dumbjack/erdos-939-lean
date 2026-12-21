module
public import Erdos939.Ev4OT2
public import Erdos939.Ev4C35_45_0
public import Erdos939.Ev4C35_45_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_35_45_raw : sumPairsOK ev4cv2 ev4O35.values ev4O45.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket45 rfl [ev4cr_35_45_0, ev4cr_35_45_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_35_45_0
  · exact ev4ch_35_45_1
theorem ev4p_35_45 : sumPairsOK ev4cv2 ev4O35.values ev4O45.values := ev4p_35_45_raw
end JSP000780.Finite
