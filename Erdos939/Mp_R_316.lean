module
public import Erdos939.AO_1_3_4
public import Erdos939.AR_1_3_208
public import Erdos939.BmBP_93

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_1_3_237_205_0 : List (Nat × List Nat) := [(37836464879858125,[]),(46535525706158125,[]),(60368677619258125,[462875]),(68341099479908125,[]),(72611154626408125,[]),(81748359757358125,[]),(86627539635008125,[]),(114377829937808125,[]),(120643677782558125,[434172]),(140992297824308125,[]),(155919445997258125,[577047,1635114]),(163812559673108125,[557253]),(180493955883158125,[939238])]
theorem hM_1_3_237_205_0 : allRevDiffCertsList 2000003 aEmR_1_3_208 bmB_1_1_237 aFast_1_3_208 kB_1_1_237 rM_1_3_237_205_0 = true := by decide
end JSP000780.Finite
