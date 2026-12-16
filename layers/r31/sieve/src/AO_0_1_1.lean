import A2_0_1_0
import OSqOrb1
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_0_1_80 (n : Nat) : Bool := aOraclePar 524287 aEm2_0_1_80 1 oSqOrb1 n
end JSP000780.Finite
