module
public import Erdos939.A2_2_1_0
public import Erdos939.AF_2_1_0
public import Erdos939.OSq105
public import Erdos939.OSq225

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_2_1_0_105_0 : shiftsInBandOK 2000003 524287 aEm_2_1_0 aEm2_2_1_0 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 105 0 1) ((oSq105.values.drop 0).take 2000) = true := by decide
theorem hASh_2_1_0_105_1 : shiftsInBandOK 2000003 524287 aEm_2_1_0 aEm2_2_1_0 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 105 0 1) ((oSq105.values.drop 2000).take 2000) = true := by decide
theorem hASh_2_1_0_225_0 : shiftsInBandOK 2000003 524287 aEm_2_1_0 aEm2_2_1_0 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 225 0 1) ((oSq225.values.drop 0).take 2000) = true := by decide
theorem hASh_2_1_0_225_1 : shiftsInBandOK 2000003 524287 aEm_2_1_0 aEm2_2_1_0 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 225 0 1) ((oSq225.values.drop 2000).take 2000) = true := by decide
end JSP000780.Finite
