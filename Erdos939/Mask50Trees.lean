module
public import Erdos939.Mask50ETree0
public import Erdos939.Mask50ETree1
public import Erdos939.Mask50ETree2
public import Erdos939.Mask50OTrees

@[expose] public section
namespace JSP000780.Finite
def m50E : Nat → SearchTree
  | 0 => m50E0
  | 1 => m50E1
  | 2 => m50E2
  | _ => SearchTree.empty
end JSP000780.Finite
