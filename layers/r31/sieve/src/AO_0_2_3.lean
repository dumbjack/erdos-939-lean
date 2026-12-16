import A2_0_2_0
import A2_0_2_1
import ONsOrb3
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_0_2_16 (n : Nat) : Bool := aOraclePar 524287 aEm2_0_2_16 2 oNsOrb3 n
def aFast_0_2_32 (n : Nat) : Bool := aOraclePar 524287 aEm2_0_2_32 2 oNsOrb3 n
def aFast_0_2_64 (n : Nat) : Bool := aOraclePar 524287 aEm2_0_2_64 2 oNsOrb3 n
def aFast_0_2_128 (n : Nat) : Bool := aOraclePar 524287 aEm2_0_2_128 2 oNsOrb3 n
end JSP000780.Finite
