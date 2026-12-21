module
public import Erdos939.CovNsCore

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hCovNsL_23 : (List.range' 11987 2048).all (fun x => (fastOddNS_At sieveOddB 8001 1789 613 x).all oNsOrSq) = true := by decide
end JSP000780.Finite
