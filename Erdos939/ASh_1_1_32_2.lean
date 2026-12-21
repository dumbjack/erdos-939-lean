module
public import Erdos939.A2_1_1_0
public import Erdos939.AF_1_1_32
public import Erdos939.AR_1_1_32
public import Erdos939.OSq1

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_1_1_32_1_2 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 1 32 1) ((oSq1.values.drop 4000).take 2000) = true := by decide
theorem hASh_1_1_32_1_3 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 1 32 1) ((oSq1.values.drop 6000).take 2000) = true := by decide
theorem hASh_1_1_32_1_4 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 1 32 1) ((oSq1.values.drop 8000).take 2000) = true := by decide
theorem hASh_1_1_32_1_5 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 1 32 1) ((oSq1.values.drop 10000).take 2000) = true := by decide
theorem hASh_1_1_32_1_6 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 1 32 1) ((oSq1.values.drop 12000).take 2000) = true := by decide
theorem hASh_1_1_32_1_7 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 1 32 1) ((oSq1.values.drop 14000).take 2000) = true := by decide
theorem hASh_1_1_32_1_8 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 1 32 1) ((oSq1.values.drop 16000).take 2000) = true := by decide
theorem hASh_1_1_32_1_9 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 1 32 1) ((oSq1.values.drop 18000).take 2000) = true := by decide
end JSP000780.Finite
