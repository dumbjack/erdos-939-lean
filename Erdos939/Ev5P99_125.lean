module
public import Erdos939.Ev5OT3
public import Erdos939.Ev5C99_125_0
public import Erdos939.Ev5C99_125_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_99_125_raw : sumPairsOK ev5cv2 ev5O125.values ev5O99.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket99 (by decide) [ev5cr_99_125_0, ev5cr_99_125_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev5ch_99_125_0
  · exact ev5ch_99_125_1
theorem ev5p_99_125 : sumPairsOK ev5cv2 ev5O99.values ev5O125.values := sumPairsOK_comm ev5p_99_125_raw
end JSP000780.Finite
