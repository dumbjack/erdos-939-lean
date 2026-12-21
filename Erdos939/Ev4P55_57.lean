module
public import Erdos939.Ev4OT3
public import Erdos939.Ev4C55_57_0
public import Erdos939.Ev4C55_57_1
public import Erdos939.Ev4C55_57_2
public import Erdos939.Ev4C55_57_3

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_55_57_raw : sumPairsOK ev4cv1 ev4O55.values ev4O57.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket57 (by decide) [ev4cr_55_57_0, ev4cr_55_57_1, ev4cr_55_57_2, ev4cr_55_57_3] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl
  · exact ev4ch_55_57_0
  · exact ev4ch_55_57_1
  · exact ev4ch_55_57_2
  · exact ev4ch_55_57_3
theorem ev4p_55_57 : sumPairsOK ev4cv1 ev4O55.values ev4O57.values := ev4p_55_57_raw
end JSP000780.Finite
