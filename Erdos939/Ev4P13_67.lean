module
public import Erdos939.Ev4OT4
public import Erdos939.Ev4C13_67_0
public import Erdos939.Ev4C13_67_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_13_67_raw : sumPairsOK ev4cv2 ev4O67.values ev4O13.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket13 rfl [ev4cr_13_67_0, ev4cr_13_67_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_13_67_0
  · exact ev4ch_13_67_1
theorem ev4p_13_67 : sumPairsOK ev4cv2 ev4O13.values ev4O67.values := sumPairsOK_comm ev4p_13_67_raw
end JSP000780.Finite
