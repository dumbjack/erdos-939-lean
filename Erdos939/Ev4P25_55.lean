module
public import Erdos939.Ev4OT3
public import Erdos939.Ev4C25_55_0
public import Erdos939.Ev4C25_55_1
public import Erdos939.Ev4C25_55_2
public import Erdos939.Ev4C25_55_3

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_25_55_raw : sumPairsOK ev4cv2 ev4O55.values ev4O25.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket25 rfl [ev4cr_25_55_0, ev4cr_25_55_1, ev4cr_25_55_2, ev4cr_25_55_3] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl
  · exact ev4ch_25_55_0
  · exact ev4ch_25_55_1
  · exact ev4ch_25_55_2
  · exact ev4ch_25_55_3
theorem ev4p_25_55 : sumPairsOK ev4cv2 ev4O25.values ev4O55.values := sumPairsOK_comm ev4p_25_55_raw
end JSP000780.Finite
