import A2_0_1_1
import AF_0_1_192
import AR_0_1_192
import OSq81
import OSq9
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_0_1_192_9_0 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 9 192 1) ((oSq9.values.drop 0).take 2000) = true := by decide
theorem hASh_0_1_192_9_1 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 9 192 1) ((oSq9.values.drop 2000).take 2000) = true := by decide
theorem hASh_0_1_192_9_2 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 9 192 1) ((oSq9.values.drop 4000).take 2000) = true := by decide
theorem hASh_0_1_192_9_3 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 9 192 1) ((oSq9.values.drop 6000).take 2000) = true := by decide
theorem hASh_0_1_192_81_0 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 81 192 1) ((oSq81.values.drop 0).take 2000) = true := by decide
theorem hASh_0_1_192_81_1 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 81 192 1) ((oSq81.values.drop 2000).take 2000) = true := by decide
theorem hASh_0_1_192_81_2 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 81 192 1) ((oSq81.values.drop 4000).take 2000) = true := by decide
theorem hASh_0_1_192_81_3 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 81 192 1) ((oSq81.values.drop 6000).take 2000) = true := by decide
end JSP000780.Finite
