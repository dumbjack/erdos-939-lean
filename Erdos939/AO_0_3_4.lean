module
public import Erdos939.A2_0_3_1
public import Erdos939.A2_0_3_2
public import Erdos939.ONsOrb4

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def aFast_0_3_112 (n : Nat) : Bool := aOracleAll 524287 aEm2_0_3_112 (fun _ => SearchTree.empty) oNsOrb4 n
def aFast_0_3_176 (n : Nat) : Bool := aOracleAll 524287 aEm2_0_3_176 (fun _ => SearchTree.empty) oNsOrb4 n
def aFast_0_3_208 (n : Nat) : Bool := aOracleAll 524287 aEm2_0_3_208 (fun _ => SearchTree.empty) oNsOrb4 n
def aFast_0_3_224 (n : Nat) : Bool := aOracleAll 524287 aEm2_0_3_224 (fun _ => SearchTree.empty) oNsOrb4 n
end JSP000780.Finite
