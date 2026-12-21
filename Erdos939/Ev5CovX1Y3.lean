module
public import Erdos939.Ev5Trees

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev5covX1Y3 : allOddPow 144115188075855872 (1 ^ 4) 5 (allOddZW 144115188075855872 362 141 (oddCovered 192 32 35184372088832 4503599627370496 ev5O ev5C)) 256 1057 = true := by decide
end JSP000780.Finite
