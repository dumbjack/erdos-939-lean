module
public import Erdos939.A2_1_3_0
public import Erdos939.OSqOrb0
public import Erdos939.ONsOrb0

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_1_3_0 (n : Nat) : Bool := aOracleAll 524287 aEm2_1_3_0 oSqOrb0 oNsOrb0 n
end JSP000780.Finite
