module
public import Erdos939.AO_0_2_2
public import Erdos939.AR_0_2_192
public import Erdos939.BmBP_52
public import Erdos939.BmB_0_0_145

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_2_121_73_0 : List (Nat × List Nat) := [(1466244149368633,[]),(1914525150638953,[976679]),(3885269929808473,[1045812,1288408]),(5858004857707273,[103825])]
theorem hM_0_2_121_73_0 : allRevDiffCertsList 2000003 aEmR_0_2_192 bmB_0_0_121 aFast_0_2_192 kB_0_0_121 rM_0_2_121_73_0 = true := by decide
def rM_0_2_145_97_0 : List (Nat × List Nat) := [(2403089884859137,[821031,924124])]
theorem hM_0_2_145_97_0 : allRevDiffCertsList 2000003 aEmR_0_2_192 bmB_0_0_145 aFast_0_2_192 kB_0_0_145 rM_0_2_145_97_0 = true := by decide
end JSP000780.Finite
