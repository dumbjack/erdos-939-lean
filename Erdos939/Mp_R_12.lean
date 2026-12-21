module
public import Erdos939.AO_0_1_1
public import Erdos939.AR_0_1_80
public import Erdos939.BmBP_53

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_5_201_41_0 : List (Nat × List Nat) := [(1403871411605561,[]),(2334632324951321,[]),(3290112317342441,[]),(5498340776898521,[]),(7269077684486441,[]),(10256666173921481,[631783]),(15186384600455801,[]),(18890047828535561,[])]
theorem hM_0_5_201_41_0 : allRevDiffCertsList 2000003 aEmR_0_1_80 bmB_0_0_201 aFast_0_1_80 kB_0_0_201 rM_0_5_201_41_0 = true := by decide
end JSP000780.Finite
