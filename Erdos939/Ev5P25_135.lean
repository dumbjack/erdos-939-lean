module
public import Erdos939.Ev5OT0
public import Erdos939.Ev5C25_135_0
public import Erdos939.Ev5C25_135_1
public import Erdos939.Ev5C25_135_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_25_135_raw : sumPairsOK ev5cv1 ev5O25.values ev5O135.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket135 rfl [ev5cr_25_135_0, ev5cr_25_135_1, ev5cr_25_135_2] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ev5ch_25_135_0
  · exact ev5ch_25_135_1
  · exact ev5ch_25_135_2
theorem ev5p_25_135 : sumPairsOK ev5cv1 ev5O25.values ev5O135.values := ev5p_25_135_raw
end JSP000780.Finite
