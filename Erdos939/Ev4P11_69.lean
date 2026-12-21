module
public import Erdos939.Ev4OT0
public import Erdos939.Ev4C11_69_0
public import Erdos939.Ev4C11_69_1
public import Erdos939.Ev4C11_69_2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4p_11_69_raw : sumPairsOK ev4cv2 ev4O11.values ev4O69.values := by
  refine sumPairsOK_of_chunks (by decide) ev4bucket69 rfl [ev4cr_11_69_0, ev4cr_11_69_1, ev4cr_11_69_2] (by decide) ?_
  intro ch hch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact ev4ch_11_69_0
  · exact ev4ch_11_69_1
  · exact ev4ch_11_69_2
theorem ev4p_11_69 : sumPairsOK ev4cv2 ev4O11.values ev4O69.values := ev4p_11_69_raw
end JSP000780.Finite
