module
public import Erdos939.OSq9
public import Erdos939.OSq81
public import Erdos939.OSq129
public import Erdos939.OSq201

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def oSqOrb2 : Nat → SearchTree
  | 9 => oSq9
  | 81 => oSq81
  | 129 => oSq129
  | 201 => oSq201
  | _ => SearchTree.empty
end JSP000780.Finite
