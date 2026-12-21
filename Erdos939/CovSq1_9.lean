module
public import Erdos939.OSqAll

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hCovSq1_9 : sqRootSliceAt oSqAll sieveOddXMAX 1 36000 1837 = true := by decide
end JSP000780.Finite
