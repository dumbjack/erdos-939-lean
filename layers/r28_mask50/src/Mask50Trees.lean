import Mask50ETree0
import Mask50ETree1
import Mask50ETree2
import Mask50OTrees
namespace JSP000780.Finite
def m50E : Nat → SearchTree
  | 0 => m50E0
  | 1 => m50E1
  | 2 => m50E2
  | _ => SearchTree.empty
end JSP000780.Finite
