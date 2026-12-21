module
public import Erdos939.Ev4OT4
public import Erdos939.Ev4C67_77_0
public import Erdos939.Ev4C67_77_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_67_77_raw : sumPairsOK ev4cv0 ev4O67.values ev4O77.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket77 rfl [ev4cr_67_77_0, ev4cr_67_77_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_67_77_0
  · exact ev4ch_67_77_1
theorem ev4p_67_77 : sumPairsOK ev4cv0 ev4O67.values ev4O77.values := ev4p_67_77_raw
end JSP000780.Finite
