module
public import Erdos939.AF_0_3_80
public import Erdos939.AO_0_3_1
public import Erdos939.BmCP_19

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_3_191_31_0 : List (Nat × List Nat) := [(254194901951,[]),(14872581271151,[]),(136023078872351,[]),(610321959584351,[]),(627468437145551,[]),(2020117440730751,[]),(3196302353286911,[]),(3721667559464591,[]),(5207576397467951,[]),(7260060594622511,[614855]),(9273284218074431,[]),(11541700626397151,[]),(18334336425518111,[]),(21230612405849471,[]),(22928145945758351,[]),(33126933817156271,[]),(35709067632033551,[])]
theorem hM_0_3_191_31_0 : allDiffCertsList 2000003 aEm_0_3_80 bmC_0_1_31 aFast_0_3_80 kC_0_1_31 rM_0_3_191_31_0 = true := by decide
end JSP000780.Finite
