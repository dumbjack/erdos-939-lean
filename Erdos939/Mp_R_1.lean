module
public import Erdos939.AO_0_0_3
public import Erdos939.AR_0_0_64
public import Erdos939.BmBP_52
public import Erdos939.BmB_0_0_1
public import Erdos939.BmB_0_0_25
public import Erdos939.BmB_0_0_9

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_4_1_65_0 : List (Nat × List Nat) := [(1663150384360625,[35431,1329559,1601332,1725918,1785693,1810892]),(2174571438040625,[510282,596040,682210,847046,900253,1163745,1222072,1326065,1371383,1903924]),(2507610335110625,[362545,1085992,1140305,1354563,1643886,1967989]),(3278703996790625,[72393,671891,1756515]),(7002096675760625,[180589,1197025,1214507,1251792,1477719,1511419]),(12286946415460625,[197450,299913,759019,869883,998479,1309309,1447453,1744415]),(25200900794710625,[969733,1357087,1472411,1798665,1892645,1966735])]
theorem hM_0_4_1_65_0 : allRevDiffCertsList 2000003 aEmR_0_0_64 bmB_0_0_1 aFast_0_0_64 kB_0_0_1 rM_0_4_1_65_0 = true := by decide
def rM_0_4_9_73_0 : List (Nat × List Nat) := [(1466244149368633,[81288,1243950,1563614]),(3885269929808473,[328621,606083,700800,1810372,1943900]),(5858004857707273,[77925,890147,906071])]
theorem hM_0_4_9_73_0 : allRevDiffCertsList 2000003 aEmR_0_0_64 bmB_0_0_9 aFast_0_0_64 kB_0_0_9 rM_0_4_9_73_0 = true := by decide
def rM_0_4_25_89_0 : List (Nat × List Nat) := [(3949499151148169,[841507])]
theorem hM_0_4_25_89_0 : allRevDiffCertsList 2000003 aEmR_0_0_64 bmB_0_0_25 aFast_0_0_64 kB_0_0_25 rM_0_4_25_89_0 = true := by decide
def rM_0_4_121_185_0 : List (Nat × List Nat) := [(2068105597975625,[]),(6047766102325625,[])]
theorem hM_0_4_121_185_0 : allRevDiffCertsList 2000003 aEmR_0_0_64 bmB_0_0_121 aFast_0_0_64 kB_0_0_121 rM_0_4_121_185_0 = true := by decide
end JSP000780.Finite
