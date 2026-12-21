module
public import Erdos939.Ev4OT0
public import Erdos939.Ev4C5_75_0
public import Erdos939.Ev4C5_75_1
public import Erdos939.Ev4C5_75_2
public import Erdos939.Ev4C5_75_3
public import Erdos939.Ev4C5_75_4

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_5_75_raw : sumPairsOK ev4cv2 ev4O5.values ev4O75.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket75 (by decide) [ev4cr_5_75_0, ev4cr_5_75_1, ev4cr_5_75_2, ev4cr_5_75_3, ev4cr_5_75_4] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl
  · exact ev4ch_5_75_0
  · exact ev4ch_5_75_1
  · exact ev4ch_5_75_2
  · exact ev4ch_5_75_3
  · exact ev4ch_5_75_4
theorem ev4p_5_75 : sumPairsOK ev4cv2 ev4O5.values ev4O75.values := ev4p_5_75_raw
end JSP000780.Finite
