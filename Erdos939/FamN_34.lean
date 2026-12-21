module
public import Erdos939.CNsBand

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hFam_70_0 : oddFamilyNSSliceOK cNsBand 1 1 3 1 1 849 2801 0 977 = true := by decide
theorem hFam_71_0 : oddFamilyNSSliceOK cNsBand 5 1 3 1 1 115 167 0 27 = true := by decide
theorem hFam_72_0 : oddFamilyNSSliceOK cNsBand 7 1 3 1 1 75 93 0 10 = true := by decide
theorem hFam_73_0 : oddFamilyNSSliceOK cNsBand 1 1 5 1 1 347 605 0 130 = true := by decide
theorem hFam_74_0 : oddFamilyNSSliceOK cNsBand 1 1 7 1 1 193 219 0 14 = true := by decide
theorem hFam_76_0 : oddFamilyNSSliceOK cNsBand 1 1 1 1 3 491 709 0 110 = true := by decide
end JSP000780.Finite
