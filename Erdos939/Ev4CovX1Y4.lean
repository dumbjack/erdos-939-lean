module
public import Erdos939.Ev4Trees

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev4covX1Y4 : allOddPow 288230376151711744 (1 ^ 4) 5 (allOddZW 288230376151711744 406 156 (oddCovered 96 16 70368744177664 18014398509481984 ev4O ev4C)) 256 1557 = true := by decide
end JSP000780.Finite
