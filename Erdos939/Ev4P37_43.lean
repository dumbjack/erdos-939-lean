module
public import Erdos939.Ev4OT2
public import Erdos939.Ev4C37_43_0
public import Erdos939.Ev4C37_43_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_37_43_raw : sumPairsOK ev4cv2 ev4O43.values ev4O37.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket37 rfl [ev4cr_37_43_0, ev4cr_37_43_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_37_43_0
  · exact ev4ch_37_43_1
theorem ev4p_37_43 : sumPairsOK ev4cv2 ev4O37.values ev4O43.values := sumPairsOK_comm ev4p_37_43_raw
end JSP000780.Finite
