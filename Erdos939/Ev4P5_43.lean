module
public import Erdos939.Ev4OT2
public import Erdos939.Ev4C5_43_0
public import Erdos939.Ev4C5_43_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_5_43_raw : sumPairsOK ev4cv0 ev4O43.values ev4O5.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket5 rfl [ev4cr_5_43_0, ev4cr_5_43_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_5_43_0
  · exact ev4ch_5_43_1
theorem ev4p_5_43 : sumPairsOK ev4cv0 ev4O5.values ev4O43.values := sumPairsOK_comm ev4p_5_43_raw
end JSP000780.Finite
