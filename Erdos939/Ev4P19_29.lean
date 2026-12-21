module
public import Erdos939.Ev4OT1
public import Erdos939.Ev4C19_29_0
public import Erdos939.Ev4C19_29_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_19_29_raw : sumPairsOK ev4cv0 ev4O19.values ev4O29.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket29 rfl [ev4cr_19_29_0, ev4cr_19_29_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_19_29_0
  · exact ev4ch_19_29_1
theorem ev4p_19_29 : sumPairsOK ev4cv0 ev4O19.values ev4O29.values := ev4p_19_29_raw
end JSP000780.Finite
