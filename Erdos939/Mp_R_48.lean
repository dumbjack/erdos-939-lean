module
public import Erdos939.AO_0_2_1
public import Erdos939.AR_0_2_160
public import Erdos939.BmBP_52

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_2_121_41_0 : List (Nat × List Nat) := [(1403871411605561,[]),(1604126537910041,[1959348]),(2334632324951321,[]),(2944100821683881,[]),(3290112317342441,[]),(4072697783857241,[1595197]),(4512608413302281,[]),(5498340776898521,[]),(7269077684486441,[]),(7944834465183161,[]),(10256666173921481,[]),(12056042734396601,[]),(13039717491863081,[]),(15186384600455801,[]),(16354048273606361,[990847]),(18890047828535561,[])]
theorem hM_0_2_121_41_0 : allRevDiffCertsList 2000003 aEmR_0_2_160 bmB_0_0_121 aFast_0_2_160 kB_0_0_121 rM_0_2_121_41_0 = true := by decide
end JSP000780.Finite
