module
public import Erdos939.Ev4OT3
public import Erdos939.Ev4C27_53_0
public import Erdos939.Ev4C27_53_1
public import Erdos939.Ev4C27_53_2
public import Erdos939.Ev4C27_53_3
public import Erdos939.Ev4C27_53_4

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_27_53_raw : sumPairsOK ev4cv2 ev4O53.values ev4O27.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket27 rfl [ev4cr_27_53_0, ev4cr_27_53_1, ev4cr_27_53_2, ev4cr_27_53_3, ev4cr_27_53_4] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl
  · exact ev4ch_27_53_0
  · exact ev4ch_27_53_1
  · exact ev4ch_27_53_2
  · exact ev4ch_27_53_3
  · exact ev4ch_27_53_4
theorem ev4p_27_53 : sumPairsOK ev4cv2 ev4O27.values ev4O53.values := sumPairsOK_comm ev4p_27_53_raw
end JSP000780.Finite
