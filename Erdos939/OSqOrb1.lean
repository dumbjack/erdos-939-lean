module
public import Erdos939.OSq25
public import Erdos939.OSq145

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def oSqOrb1 : Nat → SearchTree
  | 25 => oSq25
  | 145 => oSq145
  | _ => SearchTree.empty
end JSP000780.Finite
