module
public import Erdos939.CNsBand

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hFam_4_0 : oddFamilyNSSliceOK cNsBand 11 1 1 1 1 291 1137 0 424 = true := by decide
theorem hFam_5_0 : oddFamilyNSSliceOK cNsBand 13 1 1 1 1 235 849 0 308 = true := by decide
theorem hFam_6_0 : oddFamilyNSSliceOK cNsBand 15 1 1 1 1 197 661 0 233 = true := by decide
theorem hFam_7_0 : oddFamilyNSSliceOK cNsBand 17 1 1 1 1 169 531 0 182 = true := by decide
theorem hFam_8_0 : oddFamilyNSSliceOK cNsBand 19 1 1 1 1 147 437 0 146 = true := by decide
theorem hFam_9_0 : oddFamilyNSSliceOK cNsBand 21 1 1 1 1 129 367 0 120 = true := by decide
end JSP000780.Finite
