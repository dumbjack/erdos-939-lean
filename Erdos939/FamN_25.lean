module
public import Erdos939.CNsBand

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hFam_1_3000 : oddFamilyNSSliceOK cNsBand 3 1 1 1 1 1469 11065 3000 1500 = true := by decide
end JSP000780.Finite
