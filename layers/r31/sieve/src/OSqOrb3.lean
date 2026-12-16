import OSq1
import OSq49
import OSq121
import OSq169
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def oSqOrb3 : Nat → SearchTree
  | 1 => oSq1
  | 49 => oSq49
  | 121 => oSq121
  | 169 => oSq169
  | _ => SearchTree.empty
end JSP000780.Finite
