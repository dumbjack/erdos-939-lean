module
public import Erdos939.A2_0_2_1
public import Erdos939.A2_0_2_2
public import Erdos939.ONsOrb1

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_0_2_80 (n : Nat) : Bool := aOraclePar 524287 aEm2_0_2_80 2 oNsOrb1 n
def aFast_0_2_160 (n : Nat) : Bool := aOraclePar 524287 aEm2_0_2_160 2 oNsOrb1 n
end JSP000780.Finite
