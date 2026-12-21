module
public import Erdos939.Ev4OT3
public import Erdos939.Ev4C21_59_0
public import Erdos939.Ev4C21_59_1
public import Erdos939.Ev4C21_59_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_21_59_raw : sumPairsOK ev4cv2 ev4O59.values ev4O21.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket21 rfl [ev4cr_21_59_0, ev4cr_21_59_1, ev4cr_21_59_2] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ev4ch_21_59_0
  · exact ev4ch_21_59_1
  · exact ev4ch_21_59_2
theorem ev4p_21_59 : sumPairsOK ev4cv2 ev4O21.values ev4O59.values := sumPairsOK_comm ev4p_21_59_raw
end JSP000780.Finite
