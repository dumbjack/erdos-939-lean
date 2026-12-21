module
public import Erdos939.OSqAll

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hCovSq3_4 : (List.range' 23 64).all (fun v => if v % 2 = 1 then extendSqU oSqAll sieveOddXMAX (v ^ 3) 37837 1 else true) = true := by decide
end JSP000780.Finite
