module
public import Erdos939.CSqBand
public import Erdos939.CSqRoots

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hFam_59_1500 : oddFamilySqSliceOK cSqBand cSqRoots 3 1 1115 4853 1500 370 = true := by decide
theorem hFam_65_0 : oddFamilySqSliceOK cSqBand cSqRoots 5 1 519 1353 0 418 = true := by decide
theorem hFam_67_0 : oddFamilySqSliceOK cSqBand cSqRoots 7 1 313 583 0 136 = true := by decide
theorem hFam_69_0 : oddFamilySqSliceOK cSqBand cSqRoots 11 1 159 187 0 15 = true := by decide
theorem hFam_75_0 : oddFamilySqSliceOK cSqBand cSqRoots 1 3 645 1229 0 293 = true := by decide
end JSP000780.Finite
