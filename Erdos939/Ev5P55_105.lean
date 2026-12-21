module
public import Erdos939.Ev5OT1
public import Erdos939.Ev5C55_105_0
public import Erdos939.Ev5C55_105_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_55_105_raw : sumPairsOK ev5cv1 ev5O55.values ev5O105.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket105 (by decide) [ev5cr_55_105_0, ev5cr_55_105_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev5ch_55_105_0
  · exact ev5ch_55_105_1
theorem ev5p_55_105 : sumPairsOK ev5cv1 ev5O55.values ev5O105.values := ev5p_55_105_raw
end JSP000780.Finite
