module
public import Erdos939.AO_0_0_1
public import Erdos939.AR_0_0_160
public import Erdos939.BmBP_52

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_4_121_41_0 : List (Nat × List Nat) := [(1604126537910041,[72995]),(3290112317342441,[]),(7269077684486441,[]),(10256666173921481,[]),(12056042734396601,[]),(16354048273606361,[1754447]),(18890047828535561,[496305])]
theorem hM_0_4_121_41_0 : allRevDiffCertsList 2000003 aEmR_0_0_160 bmB_0_0_121 aFast_0_0_160 kB_0_0_121 rM_0_4_121_41_0 = true := by decide
end JSP000780.Finite
