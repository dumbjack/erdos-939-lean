module
public import Erdos939.AF_1_3_176
public import Erdos939.AO_1_3_4
public import Erdos939.BmCP_24

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_1_3_229_165_1 : List (Nat × List Nat) := [(2167003034419413109,[]),(2518976902008822949,[214582]),(2623021899719239909,[]),(2676432076787715829,[]),(2957185835943515029,[]),(3073044459165024469,[537188,1534889]),(3216682364952536149,[586494]),(3630460632823947349,[151]),(3994633929959999269,[538239,1629276]),(4061074838622777349,[893594])]
theorem hM_1_3_229_165_1 : allDiffCertsList 2000003 aEm_1_3_176 bmC_1_1_165 aFast_1_3_176 kC_1_1_165 rM_1_3_229_165_1 = true := by decide
end JSP000780.Finite
