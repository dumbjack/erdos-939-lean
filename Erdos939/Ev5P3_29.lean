module
public import Erdos939.Ev5OT0
public import Erdos939.Ev5C3_29_0
public import Erdos939.Ev5C3_29_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_3_29_raw : sumPairsOK ev5cv2 ev5O29.values ev5O3.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket3 rfl [ev5cr_3_29_0, ev5cr_3_29_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev5ch_3_29_0
  · exact ev5ch_3_29_1
theorem ev5p_3_29 : sumPairsOK ev5cv2 ev5O3.values ev5O29.values := sumPairsOK_comm ev5p_3_29_raw
end JSP000780.Finite
