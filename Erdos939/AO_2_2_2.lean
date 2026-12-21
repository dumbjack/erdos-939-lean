module
public import Erdos939.A2_2_2_0
public import Erdos939.A2_2_2_1
public import Erdos939.A2_2_2_2
public import Erdos939.ONsOrb2

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_2_2_48 (n : Nat) : Bool := aOraclePar 524287 aEm2_2_2_48 2 oNsOrb2 n
def aFast_2_2_96 (n : Nat) : Bool := aOraclePar 524287 aEm2_2_2_96 2 oNsOrb2 n
def aFast_2_2_144 (n : Nat) : Bool := aOraclePar 524287 aEm2_2_2_144 2 oNsOrb2 n
def aFast_2_2_192 (n : Nat) : Bool := aOraclePar 524287 aEm2_2_2_192 2 oNsOrb2 n
end JSP000780.Finite
