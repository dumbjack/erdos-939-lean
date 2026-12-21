module
public import Erdos939.Ev4OT4
public import Erdos939.Ev4C39_73_0
public import Erdos939.Ev4C39_73_1
public import Erdos939.Ev4C39_73_2
public import Erdos939.Ev4C39_73_3
public import Erdos939.Ev4C39_73_4

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_39_73_raw : sumPairsOK ev4cv1 ev4O73.values ev4O39.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket39 rfl [ev4cr_39_73_0, ev4cr_39_73_1, ev4cr_39_73_2, ev4cr_39_73_3, ev4cr_39_73_4] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl
  · exact ev4ch_39_73_0
  · exact ev4ch_39_73_1
  · exact ev4ch_39_73_2
  · exact ev4ch_39_73_3
  · exact ev4ch_39_73_4
theorem ev4p_39_73 : sumPairsOK ev4cv1 ev4O39.values ev4O73.values := sumPairsOK_comm ev4p_39_73_raw
end JSP000780.Finite
