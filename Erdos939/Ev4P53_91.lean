module
public import Erdos939.Ev4OT5
public import Erdos939.Ev4C53_91_0
public import Erdos939.Ev4C53_91_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_53_91_raw : sumPairsOK ev4cv0 ev4O91.values ev4O53.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket53 (by decide) [ev4cr_53_91_0, ev4cr_53_91_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_53_91_0
  · exact ev4ch_53_91_1
theorem ev4p_53_91 : sumPairsOK ev4cv0 ev4O53.values ev4O91.values := sumPairsOK_comm ev4p_53_91_raw
end JSP000780.Finite
