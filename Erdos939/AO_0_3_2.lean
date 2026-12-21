module
public import Erdos939.A2_0_3_0
public import Erdos939.A2_0_3_1
public import Erdos939.A2_0_3_2
public import Erdos939.OSqOrb2
public import Erdos939.ONsOrb2

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_0_3_48 (n : Nat) : Bool := aOracleAll 524287 aEm2_0_3_48 oSqOrb2 oNsOrb2 n
def aFast_0_3_96 (n : Nat) : Bool := aOracleAll 524287 aEm2_0_3_96 oSqOrb2 oNsOrb2 n
def aFast_0_3_144 (n : Nat) : Bool := aOracleAll 524287 aEm2_0_3_144 oSqOrb2 oNsOrb2 n
def aFast_0_3_192 (n : Nat) : Bool := aOracleAll 524287 aEm2_0_3_192 oSqOrb2 oNsOrb2 n
end JSP000780.Finite
