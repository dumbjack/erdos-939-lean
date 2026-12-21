module
public import Erdos939.AO_0_2_2
public import Erdos939.AR_0_2_144
public import Erdos939.BmBP_52

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_2_169_73_0 : List (Nat × List Nat) := [(1466244149368633,[]),(1914525150638953,[]),(3885269929808473,[]),(5858004857707273,[])]
theorem hM_0_2_169_73_0 : allRevDiffCertsList 2000003 aEmR_0_2_144 bmB_0_0_169 aFast_0_2_144 kB_0_0_169 rM_0_2_169_73_0 = true := by decide
end JSP000780.Finite
