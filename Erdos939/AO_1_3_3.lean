module
public import Erdos939.A2_1_3_0
public import Erdos939.A2_1_3_1
public import Erdos939.OSqOrb3
public import Erdos939.ONsOrb3

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_1_3_16 (n : Nat) : Bool := aOracleAll 524287 aEm2_1_3_16 oSqOrb3 oNsOrb3 n
def aFast_1_3_32 (n : Nat) : Bool := aOracleAll 524287 aEm2_1_3_32 oSqOrb3 oNsOrb3 n
def aFast_1_3_64 (n : Nat) : Bool := aOracleAll 524287 aEm2_1_3_64 oSqOrb3 oNsOrb3 n
def aFast_1_3_128 (n : Nat) : Bool := aOracleAll 524287 aEm2_1_3_128 oSqOrb3 oNsOrb3 n
end JSP000780.Finite
