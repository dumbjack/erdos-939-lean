module
public import Erdos939.AO_0_3_4
public import Erdos939.AR_0_3_112
public import Erdos939.BmBP_74

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_3_231_103_0 : List (Nat × List Nat) := [(1142656030807543,[]),(1240369803058183,[]),(1291512416309143,[]),(1510777566368503,[]),(1571344553463223,[]),(1632360590799463,[])]
theorem hM_0_3_231_103_0 : allRevDiffCertsList 2000003 aEmR_0_3_112 bmB_0_1_231 aFast_0_3_112 kB_0_1_231 rM_0_3_231_103_0 = true := by decide
end JSP000780.Finite
