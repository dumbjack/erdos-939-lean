module
public import Erdos939.Ev5OT5
public import Erdos939.Ev5C51_173_0
public import Erdos939.Ev5C51_173_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_51_173_raw : sumPairsOK ev5cv2 ev5O173.values ev5O51.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket51 rfl [ev5cr_51_173_0, ev5cr_51_173_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev5ch_51_173_0
  · exact ev5ch_51_173_1
theorem ev5p_51_173 : sumPairsOK ev5cv2 ev5O51.values ev5O173.values := sumPairsOK_comm ev5p_51_173_raw
end JSP000780.Finite
