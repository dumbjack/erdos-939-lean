module
public import Erdos939.Ev5OT1
public import Erdos939.Ev5C55_169_0
public import Erdos939.Ev5C55_169_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_55_169_raw : sumPairsOK ev5cv2 ev5O55.values ev5O169.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket169 rfl [ev5cr_55_169_0, ev5cr_55_169_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev5ch_55_169_0
  · exact ev5ch_55_169_1
theorem ev5p_55_169 : sumPairsOK ev5cv2 ev5O55.values ev5O169.values := ev5p_55_169_raw
end JSP000780.Finite
