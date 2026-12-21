module
public import Erdos939.AO_0_3_2
public import Erdos939.AR_0_3_96
public import Erdos939.BmBP_72
public import Erdos939.BmBP_73

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_3_205_61_0 : List (Nat × List Nat) := [(1582909448078461,[]),(2386627288110061,[]),(2887506678455101,[]),(4121360522659981,[]),(6664271065710781,[])]
theorem hM_0_3_205_61_0 : allRevDiffCertsList 2000003 aEmR_0_3_96 bmB_0_1_205 aFast_0_3_96 kB_0_1_205 rM_0_3_205_61_0 = true := by decide
def rM_0_3_215_71_0 : List (Nat × List Nat) := [(1276097139604631,[]),(1666243694464871,[1300299]),(3381416284699511,[292215]),(5098320935111111,[]),(6168301109428151,[])]
theorem hM_0_3_215_71_0 : allRevDiffCertsList 2000003 aEmR_0_3_96 bmB_0_1_215 aFast_0_3_96 kB_0_1_215 rM_0_3_215_71_0 = true := by decide
end JSP000780.Finite
