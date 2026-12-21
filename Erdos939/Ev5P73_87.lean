module
public import Erdos939.Ev5OT2
public import Erdos939.Ev5C73_87_0
public import Erdos939.Ev5C73_87_1
public import Erdos939.Ev5C73_87_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_73_87_raw : sumPairsOK ev5cv1 ev5O73.values ev5O87.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket87 rfl [ev5cr_73_87_0, ev5cr_73_87_1, ev5cr_73_87_2] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ev5ch_73_87_0
  · exact ev5ch_73_87_1
  · exact ev5ch_73_87_2
theorem ev5p_73_87 : sumPairsOK ev5cv1 ev5O73.values ev5O87.values := ev5p_73_87_raw
end JSP000780.Finite
