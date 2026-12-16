import A2_1_3_0
import A2_1_3_1
import OSqOrb3
import ONsOrb3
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
