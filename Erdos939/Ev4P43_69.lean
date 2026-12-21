module
public import Erdos939.Ev4OT2
public import Erdos939.Ev4C43_69_0
public import Erdos939.Ev4C43_69_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_43_69_raw : sumPairsOK ev4cv1 ev4O43.values ev4O69.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket69 rfl [ev4cr_43_69_0, ev4cr_43_69_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_43_69_0
  · exact ev4ch_43_69_1
theorem ev4p_43_69 : sumPairsOK ev4cv1 ev4O43.values ev4O69.values := ev4p_43_69_raw
end JSP000780.Finite
