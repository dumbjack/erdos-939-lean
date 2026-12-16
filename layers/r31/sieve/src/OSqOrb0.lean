import OSq105
import OSq225
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def oSqOrb0 : Nat → SearchTree
  | 105 => oSq105
  | 225 => oSq225
  | _ => SearchTree.empty
end JSP000780.Finite
