module
public import Erdos939.AO_0_2_3
public import Erdos939.AR_0_2_32
public import Erdos939.BmBP_52
public import Erdos939.BmB_0_0_105
public import Erdos939.BmB_0_0_25
public import Erdos939.BmB_0_0_81

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_2_25_57_0 : List (Nat × List Nat) := [(1127667787239177,[]),(1700237948680377,[]),(2057065406163657,[]),(2936065298393817,[]),(4747639743609417,[]),(7290919865501577,[]),(8330932552184937,[])]
theorem hM_0_2_25_57_0 : allRevDiffCertsList 2000003 aEmR_0_2_32 bmB_0_0_25 aFast_0_2_32 kB_0_0_25 rM_0_2_25_57_0 = true := by decide
def rM_0_2_81_113_0 : List (Nat × List Nat) := [(1538820286103153,[]),(2401079950015553,[1164534])]
theorem hM_0_2_81_113_0 : allRevDiffCertsList 2000003 aEmR_0_2_32 bmB_0_0_81 aFast_0_2_32 kB_0_0_81 rM_0_2_81_113_0 = true := by decide
def rM_0_2_105_137_0 : List (Nat × List Nat) := [(1378403112216377,[])]
theorem hM_0_2_105_137_0 : allRevDiffCertsList 2000003 aEmR_0_2_32 bmB_0_0_105 aFast_0_2_32 kB_0_0_105 rM_0_2_105_137_0 = true := by decide
def rM_0_2_121_153_0 : List (Nat × List Nat) := [(2458499136642153,[1603582]),(4795928819181513,[])]
theorem hM_0_2_121_153_0 : allRevDiffCertsList 2000003 aEmR_0_2_32 bmB_0_0_121 aFast_0_2_32 kB_0_0_121 rM_0_2_121_153_0 = true := by decide
end JSP000780.Finite
