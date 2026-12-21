module
public import Erdos939.Ev5OT4
public import Erdos939.Ev5C75_149_0
public import Erdos939.Ev5C75_149_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_75_149_raw : sumPairsOK ev5cv2 ev5O149.values ev5O75.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket75 rfl [ev5cr_75_149_0, ev5cr_75_149_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev5ch_75_149_0
  · exact ev5ch_75_149_1
theorem ev5p_75_149 : sumPairsOK ev5cv2 ev5O75.values ev5O149.values := sumPairsOK_comm ev5p_75_149_raw
end JSP000780.Finite
