module
public import Erdos939.Ev4Trees

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev4cov51 : allOddPow 288230376151711744 1 4 (allOddYZW 288230376151711744 1552 406 156 (oddCovered 96 16 70368744177664 18014398509481984 ev4O ev4C)) 256 16151 = true := by decide
end JSP000780.Finite
