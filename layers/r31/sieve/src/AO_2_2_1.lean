import A2_2_2_1
import A2_2_2_2
import ONsOrb1
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_2_2_80 (n : Nat) : Bool := aOraclePar 524287 aEm2_2_2_80 2 oNsOrb1 n
def aFast_2_2_160 (n : Nat) : Bool := aOraclePar 524287 aEm2_2_2_160 2 oNsOrb1 n
end JSP000780.Finite
