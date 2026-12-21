module
public import Erdos939.A2_1_3_1
public import Erdos939.A2_1_3_2
public import Erdos939.OSqOrb1
public import Erdos939.ONsOrb1

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_1_3_80 (n : Nat) : Bool := aOracleAll 524287 aEm2_1_3_80 oSqOrb1 oNsOrb1 n
def aFast_1_3_160 (n : Nat) : Bool := aOracleAll 524287 aEm2_1_3_160 oSqOrb1 oNsOrb1 n
end JSP000780.Finite
