import A2_0_1_0
import AF_0_1_0
import AR_0_1_0
import OSq105
import OSq225
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_0_1_0_105_0 : shiftsInBandOK 2000003 524287 aEm_0_1_0 aEm2_0_1_0 aEmR_0_1_0 true true 0 36028797018963968 (shiftsFor 105 0 1) ((oSq105.values.drop 0).take 2000) = true := by decide
theorem hASh_0_1_0_105_1 : shiftsInBandOK 2000003 524287 aEm_0_1_0 aEm2_0_1_0 aEmR_0_1_0 true true 0 36028797018963968 (shiftsFor 105 0 1) ((oSq105.values.drop 2000).take 2000) = true := by decide
theorem hASh_0_1_0_225_0 : shiftsInBandOK 2000003 524287 aEm_0_1_0 aEm2_0_1_0 aEmR_0_1_0 true true 0 36028797018963968 (shiftsFor 225 0 1) ((oSq225.values.drop 0).take 2000) = true := by decide
theorem hASh_0_1_0_225_1 : shiftsInBandOK 2000003 524287 aEm_0_1_0 aEm2_0_1_0 aEmR_0_1_0 true true 0 36028797018963968 (shiftsFor 225 0 1) ((oSq225.values.drop 2000).take 2000) = true := by decide
end JSP000780.Finite
