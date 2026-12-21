module
public import Erdos939.AO_0_2_3
public import Erdos939.AR_0_2_64
public import Erdos939.BmBP_52
public import Erdos939.BmB_0_0_25
public import Erdos939.BmB_0_0_9

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_2_9_73_0 : List (Nat × List Nat) := [(1466244149368633,[]),(1914525150638953,[]),(3885269929808473,[801255]),(5858004857707273,[])]
theorem hM_0_2_9_73_0 : allRevDiffCertsList 2000003 aEmR_0_2_64 bmB_0_0_9 aFast_0_2_64 kB_0_0_9 rM_0_2_9_73_0 = true := by decide
def rM_0_2_25_89_0 : List (Nat × List Nat) := [(1562648780267609,[]),(3949499151148169,[287266])]
theorem hM_0_2_25_89_0 : allRevDiffCertsList 2000003 aEmR_0_2_64 bmB_0_0_25 aFast_0_2_64 kB_0_0_25 rM_0_2_25_89_0 = true := by decide
def rM_0_2_49_113_0 : List (Nat × List Nat) := [(1538820286103153,[]),(2401079950015553,[])]
theorem hM_0_2_49_113_0 : allRevDiffCertsList 2000003 aEmR_0_2_64 bmB_0_0_49 aFast_0_2_64 kB_0_0_49 rM_0_2_49_113_0 = true := by decide
def rM_0_2_121_185_0 : List (Nat × List Nat) := [(2068105597975625,[]),(6047766102325625,[]),(9436559981575625,[])]
theorem hM_0_2_121_185_0 : allRevDiffCertsList 2000003 aEmR_0_2_64 bmB_0_0_121 aFast_0_2_64 kB_0_0_121 rM_0_2_121_185_0 = true := by decide
end JSP000780.Finite
