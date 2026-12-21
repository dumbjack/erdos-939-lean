module
public import Erdos939.AF_0_3_48
public import Erdos939.AO_0_3_2
public import Erdos939.BmCP_18

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_3_221_29_0 : List (Nat × List Nat) := [(527182965101,[]),(2413116168701,[]),(20821145878301,[]),(107213535210701,[]),(169273934903501,[]),(495089274256781,[]),(557901161121821,[]),(737816081880701,[]),(1265766299207501,[]),(2297468089849901,[1374626]),(3036386176626461,[]),(5793891921051101,[]),(7718485792043741,[]),(11550616599558701,[1869397]),(12642942484924301,[]),(15056872666249661,[]),(18619284153652061,[]),(24826219126109501,[]),(35330433825951341,[])]
theorem hM_0_3_221_29_0 : allDiffCertsList 2000003 aEm_0_3_48 bmC_0_1_29 aFast_0_3_48 kC_0_1_29 rM_0_3_221_29_0 = true := by decide
end JSP000780.Finite
