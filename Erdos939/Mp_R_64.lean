module
public import Erdos939.AO_0_3_0
public import Erdos939.AR_0_3_0
public import Erdos939.BmBP_64

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_3_103_103_0 : List (Nat × List Nat) := [(1142656030807543,[436162,1780508]),(1240369803058183,[723355]),(1291512416309143,[2525,1056014]),(1510777566368503,[772751]),(1571344553463223,[]),(1632360590799463,[128284])]
theorem hM_0_3_103_103_0 : allRevDiffCertsList 2000003 aEmR_0_3_0 bmB_0_1_103 aFast_0_3_0 kB_0_1_103 rM_0_3_103_103_0 = true := by decide
end JSP000780.Finite
