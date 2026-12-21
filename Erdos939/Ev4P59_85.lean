module
public import Erdos939.Ev4OT5
public import Erdos939.Ev4C59_85_0
public import Erdos939.Ev4C59_85_1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_59_85_raw : sumPairsOK ev4cv0 ev4O85.values ev4O59.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket59 rfl [ev4cr_59_85_0, ev4cr_59_85_1] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact ev4ch_59_85_0
  · exact ev4ch_59_85_1
theorem ev4p_59_85 : sumPairsOK ev4cv0 ev4O59.values ev4O85.values := sumPairsOK_comm ev4p_59_85_raw
end JSP000780.Finite
