module
public import Erdos939.AO_0_2_4
public import Erdos939.AR_0_2_224
public import Erdos939.BmBP_52
public import Erdos939.BmBP_53
public import Erdos939.BmB_0_0_105
public import Erdos939.BmB_0_0_81

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_2_81_65_0 : List (Nat × List Nat) := [(1663150384360625,[1806953]),(2174571438040625,[534960,1365508,1409995]),(2507610335110625,[321721]),(3033880332160625,[1972146]),(3278703996790625,[833729]),(3966802749040625,[873920,1246603]),(4330280766010625,[623560,917873]),(5661848117290625,[]),(7002096675760625,[]),(10753074898360625,[]),(12286946415460625,[1144862]),(17882318881060625,[1605309]),(22550595718510625,[360538,1124020]),(25200900794710625,[1027489]),(31195182084460625,[755696,1425465,1693728,1714816]),(34564715724010625,[321721,480230,1130634])]
theorem hM_0_2_81_65_0 : allRevDiffCertsList 2000003 aEmR_0_2_224 bmB_0_0_81 aFast_0_2_224 kB_0_0_81 rM_0_2_81_65_0 = true := by decide
def rM_0_2_105_89_0 : List (Nat × List Nat) := [(1562648780267609,[255497]),(3949499151148169,[])]
theorem hM_0_2_105_89_0 : allRevDiffCertsList 2000003 aEmR_0_2_224 bmB_0_0_105 aFast_0_2_224 kB_0_0_105 rM_0_2_105_89_0 = true := by decide
def rM_0_2_121_105_0 : List (Nat × List Nat) := [(1663262895065625,[]),(5505858379085625,[]),(14082393641675625,[])]
theorem hM_0_2_121_105_0 : allRevDiffCertsList 2000003 aEmR_0_2_224 bmB_0_0_121 aFast_0_2_224 kB_0_0_121 rM_0_2_121_105_0 = true := by decide
def rM_0_2_129_113_0 : List (Nat × List Nat) := [(1538820286103153,[]),(2401079950015553,[])]
theorem hM_0_2_129_113_0 : allRevDiffCertsList 2000003 aEmR_0_2_224 bmB_0_0_129 aFast_0_2_224 kB_0_0_129 rM_0_2_129_113_0 = true := by decide
def rM_0_2_201_185_0 : List (Nat × List Nat) := [(2068105597975625,[]),(6047766102325625,[]),(9436559981575625,[])]
theorem hM_0_2_201_185_0 : allRevDiffCertsList 2000003 aEmR_0_2_224 bmB_0_0_201 aFast_0_2_224 kB_0_0_201 rM_0_2_201_185_0 = true := by decide
end JSP000780.Finite
