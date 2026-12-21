module
public import Erdos939.AO_0_1_2
public import Erdos939.AR_0_1_48
public import Erdos939.BmB_0_0_25

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_5_25_73_0 : List (Nat × List Nat) := [(5858004857707273,[])]
theorem hM_0_5_25_73_0 : allRevDiffCertsList 2000003 aEmR_0_1_48 bmB_0_0_25 aFast_0_1_48 kB_0_0_25 rM_0_5_25_73_0 = true := by decide
end JSP000780.Finite
