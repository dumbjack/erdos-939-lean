module
public import Erdos939.ONsO0_0
public import Erdos939.ONsO0_1

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def oNsOrb0 : Nat → SearchTree
  | 15 => oNs15
  | 45 => oNs45
  | 75 => oNs75
  | 105 => oNs105
  | 135 => oNs135
  | 165 => oNs165
  | 195 => oNs195
  | 225 => oNs225
  | _ => SearchTree.empty
end JSP000780.Finite
