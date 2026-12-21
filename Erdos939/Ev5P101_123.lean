module
public import Erdos939.Ev5OT3
public import Erdos939.Ev5C101_123_0
public import Erdos939.Ev5C101_123_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_101_123_raw : sumPairsOK ev5cv2 ev5O101.values ev5O123.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket123 rfl [ev5cr_101_123_0, ev5cr_101_123_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev5ch_101_123_0
  · exact ev5ch_101_123_1
theorem ev5p_101_123 : sumPairsOK ev5cv2 ev5O101.values ev5O123.values := ev5p_101_123_raw
end JSP000780.Finite
