import Ev5OT1
import Ev5C53_171_0
import Ev5C53_171_1
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_53_171_raw : sumPairsOK ev5cv2 ev5O53.values ev5O171.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket171 rfl [ev5cr_53_171_0, ev5cr_53_171_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev5ch_53_171_0
  · exact ev5ch_53_171_1
theorem ev5p_53_171 : sumPairsOK ev5cv2 ev5O53.values ev5O171.values := ev5p_53_171_raw
end JSP000780.Finite
