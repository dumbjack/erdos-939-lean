module
public import Erdos939.AO_1_3_4
public import Erdos939.AR_1_3_224
public import Erdos939.BmBP_91
public import Erdos939.BmBP_92

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_1_3_221_205_0 : List (Nat × List Nat) := [(37836464879858125,[]),(46535525706158125,[]),(60368677619258125,[]),(68341099479908125,[]),(72611154626408125,[]),(81748359757358125,[]),(86627539635008125,[]),(114377829937808125,[]),(120643677782558125,[1327397]),(140992297824308125,[]),(155919445997258125,[]),(163812559673108125,[930070]),(180493955883158125,[])]
theorem hM_1_3_221_205_0 : allRevDiffCertsList 2000003 aEmR_1_3_224 bmB_1_1_221 aFast_1_3_224 kB_1_1_221 rM_1_3_221_205_0 = true := by decide
def rM_1_3_231_215_0 : List (Nat × List Nat) := [(48744682281764375,[]),(55697863624664375,[])]
theorem hM_1_3_231_215_0 : allRevDiffCertsList 2000003 aEmR_1_3_224 bmB_1_1_231 aFast_1_3_224 kB_1_1_231 rM_1_3_231_215_0 = true := by decide
end JSP000780.Finite
