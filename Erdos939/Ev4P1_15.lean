module
public import Erdos939.Ev4OT0
public import Erdos939.Ev4C1_15_0
public import Erdos939.Ev4C1_15_1
public import Erdos939.Ev4C1_15_2
public import Erdos939.Ev4C1_15_3
public import Erdos939.Ev4C1_15_4
public import Erdos939.Ev4C1_15_5
public import Erdos939.Ev4C1_15_6

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_1_15_raw : sumPairsOK ev4cv1 ev4O15.values ev4O1.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket1 (by decide) [ev4cr_1_15_0, ev4cr_1_15_1, ev4cr_1_15_2, ev4cr_1_15_3, ev4cr_1_15_4, ev4cr_1_15_5, ev4cr_1_15_6] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ev4ch_1_15_0
  · exact ev4ch_1_15_1
  · exact ev4ch_1_15_2
  · exact ev4ch_1_15_3
  · exact ev4ch_1_15_4
  · exact ev4ch_1_15_5
  · exact ev4ch_1_15_6
theorem ev4p_1_15 : sumPairsOK ev4cv1 ev4O1.values ev4O15.values := sumPairsOK_comm ev4p_1_15_raw
end JSP000780.Finite
