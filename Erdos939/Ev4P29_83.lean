module
public import Erdos939.Ev4OT5
public import Erdos939.Ev4C29_83_0
public import Erdos939.Ev4C29_83_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_29_83_raw : sumPairsOK ev4cv1 ev4O83.values ev4O29.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket29 rfl [ev4cr_29_83_0, ev4cr_29_83_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_29_83_0
  · exact ev4ch_29_83_1
theorem ev4p_29_83 : sumPairsOK ev4cv1 ev4O29.values ev4O83.values := sumPairsOK_comm ev4p_29_83_raw
end JSP000780.Finite
