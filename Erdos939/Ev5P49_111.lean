module
public import Erdos939.Ev5OT3
public import Erdos939.Ev5C49_111_0
public import Erdos939.Ev5C49_111_1
public import Erdos939.Ev5C49_111_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5p_49_111_raw : sumPairsOK ev5cv1 ev5O111.values ev5O49.values := by
  refine sumPairsOK_of_chunks (by decide) ev5bucket49 rfl [ev5cr_49_111_0, ev5cr_49_111_1, ev5cr_49_111_2] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ev5ch_49_111_0
  · exact ev5ch_49_111_1
  · exact ev5ch_49_111_2
theorem ev5p_49_111 : sumPairsOK ev5cv1 ev5O49.values ev5O111.values := sumPairsOK_comm ev5p_49_111_raw
end JSP000780.Finite
