module
public import Erdos939.CovNsCore

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hCovNsX5_1 : (List.range' 2048 2048).all (fun y => (fastOddNS_XY sieveOddB 1789 613 5 y).all oNsOrSq) = true := by decide
end JSP000780.Finite
