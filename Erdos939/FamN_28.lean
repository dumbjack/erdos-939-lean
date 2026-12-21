module
public import Erdos939.CNsBand

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hFam_2_1500 : oddFamilyNSSliceOK cNsBand 5 1 1 1 1 775 4525 1500 376 = true := by decide
theorem hFam_3_0 : oddFamilyNSSliceOK cNsBand 7 1 1 1 1 509 2511 0 1002 = true := by decide
end JSP000780.Finite
