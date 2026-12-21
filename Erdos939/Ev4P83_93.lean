module
public import Erdos939.Ev4OT5
public import Erdos939.Ev4C83_93_0
public import Erdos939.Ev4C83_93_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_83_93_raw : sumPairsOK ev4cv2 ev4O83.values ev4O93.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket93 rfl [ev4cr_83_93_0, ev4cr_83_93_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_83_93_0
  · exact ev4ch_83_93_1
theorem ev4p_83_93 : sumPairsOK ev4cv2 ev4O83.values ev4O93.values := ev4p_83_93_raw
end JSP000780.Finite
