module
public import Erdos939.AO_0_3_3
public import Erdos939.AR_0_3_16
public import Erdos939.BmBP_73

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_3_219_235_0 : List (Nat × List Nat) := [(1345219133726875,[]),(2624192587826875,[]),(7673932604876875,[]),(11973929562626875,[])]
theorem hM_0_3_219_235_0 : allRevDiffCertsList 2000003 aEmR_0_3_16 bmB_0_1_219 aFast_0_3_16 kB_0_1_219 rM_0_3_219_235_0 = true := by decide
end JSP000780.Finite
