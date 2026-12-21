module
public import Erdos939.CSqR0
public import Erdos939.CSqR1
public import Erdos939.CSqR2
public import Erdos939.CSqR3

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def cSqRoots : SearchTree := SearchTree.node 1493281449 (SearchTree.node 431019121 cSqR0 cSqR1) (SearchTree.node 3266922649 cSqR2 cSqR3)
end JSP000780.Finite
