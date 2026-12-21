module
public import Erdos939.A2_1_0_0
public import Erdos939.OSqOrb3

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_1_0_16 (n : Nat) : Bool := aOraclePar 524287 aEm2_1_0_16 0 oSqOrb3 n
def aFast_1_0_64 (n : Nat) : Bool := aOraclePar 524287 aEm2_1_0_64 0 oSqOrb3 n
end JSP000780.Finite
