module
public import Erdos939.A2_0_1_0
public import Erdos939.A2_0_1_1
public import Erdos939.OSqOrb2

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_0_1_48 (n : Nat) : Bool := aOraclePar 524287 aEm2_0_1_48 1 oSqOrb2 n
def aFast_0_1_192 (n : Nat) : Bool := aOraclePar 524287 aEm2_0_1_192 1 oSqOrb2 n
end JSP000780.Finite
