module
public import Erdos939.A2_2_1_0
public import Erdos939.AF_2_1_32
public import Erdos939.OSq1

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_2_1_32_1_3 : shiftsInBandOK 2000003 524287 aEm_2_1_32 aEm2_2_1_32 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 1 32 1) ((oSq1.values.drop 6000).take 2000) = true := by decide
theorem hASh_2_1_32_1_4 : shiftsInBandOK 2000003 524287 aEm_2_1_32 aEm2_2_1_32 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 1 32 1) ((oSq1.values.drop 8000).take 2000) = true := by decide
theorem hASh_2_1_32_1_5 : shiftsInBandOK 2000003 524287 aEm_2_1_32 aEm2_2_1_32 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 1 32 1) ((oSq1.values.drop 10000).take 2000) = true := by decide
theorem hASh_2_1_32_1_6 : shiftsInBandOK 2000003 524287 aEm_2_1_32 aEm2_2_1_32 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 1 32 1) ((oSq1.values.drop 12000).take 2000) = true := by decide
theorem hASh_2_1_32_1_7 : shiftsInBandOK 2000003 524287 aEm_2_1_32 aEm2_2_1_32 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 1 32 1) ((oSq1.values.drop 14000).take 2000) = true := by decide
theorem hASh_2_1_32_1_8 : shiftsInBandOK 2000003 524287 aEm_2_1_32 aEm2_2_1_32 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 1 32 1) ((oSq1.values.drop 16000).take 2000) = true := by decide
theorem hASh_2_1_32_1_9 : shiftsInBandOK 2000003 524287 aEm_2_1_32 aEm2_2_1_32 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 1 32 1) ((oSq1.values.drop 18000).take 2000) = true := by decide
theorem hASh_2_1_32_1_10 : shiftsInBandOK 2000003 524287 aEm_2_1_32 aEm2_2_1_32 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 1 32 1) ((oSq1.values.drop 20000).take 2000) = true := by decide
end JSP000780.Finite
