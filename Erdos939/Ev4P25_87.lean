module
public import Erdos939.Ev4OT1
public import Erdos939.Ev4C25_87_0
public import Erdos939.Ev4C25_87_1
public import Erdos939.Ev4C25_87_2
public import Erdos939.Ev4C25_87_3
public import Erdos939.Ev4C25_87_4

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_25_87_raw : sumPairsOK ev4cv1 ev4O25.values ev4O87.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket87 rfl [ev4cr_25_87_0, ev4cr_25_87_1, ev4cr_25_87_2, ev4cr_25_87_3, ev4cr_25_87_4] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl
  · exact ev4ch_25_87_0
  · exact ev4ch_25_87_1
  · exact ev4ch_25_87_2
  · exact ev4ch_25_87_3
  · exact ev4ch_25_87_4
theorem ev4p_25_87 : sumPairsOK ev4cv1 ev4O25.values ev4O87.values := ev4p_25_87_raw
end JSP000780.Finite
