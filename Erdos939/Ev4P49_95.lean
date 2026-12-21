module
public import Erdos939.Ev4OT5
public import Erdos939.Ev4C49_95_0
public import Erdos939.Ev4C49_95_1
public import Erdos939.Ev4C49_95_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_49_95_raw : sumPairsOK ev4cv0 ev4O95.values ev4O49.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket49 (by decide) [ev4cr_49_95_0, ev4cr_49_95_1, ev4cr_49_95_2] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ev4ch_49_95_0
  · exact ev4ch_49_95_1
  · exact ev4ch_49_95_2
theorem ev4p_49_95 : sumPairsOK ev4cv0 ev4O49.values ev4O95.values := sumPairsOK_comm ev4p_49_95_raw
end JSP000780.Finite
