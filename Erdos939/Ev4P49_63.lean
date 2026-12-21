module
public import Erdos939.Ev4OT3
public import Erdos939.Ev4C49_63_0
public import Erdos939.Ev4C49_63_1
public import Erdos939.Ev4C49_63_2
public import Erdos939.Ev4C49_63_3
public import Erdos939.Ev4C49_63_4
public import Erdos939.Ev4C49_63_5
public import Erdos939.Ev4C49_63_6

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_49_63_raw : sumPairsOK ev4cv1 ev4O63.values ev4O49.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket49 (by decide) [ev4cr_49_63_0, ev4cr_49_63_1, ev4cr_49_63_2, ev4cr_49_63_3, ev4cr_49_63_4, ev4cr_49_63_5, ev4cr_49_63_6] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ev4ch_49_63_0
  · exact ev4ch_49_63_1
  · exact ev4ch_49_63_2
  · exact ev4ch_49_63_3
  · exact ev4ch_49_63_4
  · exact ev4ch_49_63_5
  · exact ev4ch_49_63_6
theorem ev4p_49_63 : sumPairsOK ev4cv1 ev4O49.values ev4O63.values := sumPairsOK_comm ev4p_49_63_raw
end JSP000780.Finite
