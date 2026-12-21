module
public import Erdos939.A2_0_2_2
public import Erdos939.AF_0_2_192
public import Erdos939.AR_0_2_192
public import Erdos939.ONsO2_0

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_0_2_192_3_0 : shiftsInBandOK 2000003 524287 aEm_0_2_192 aEm2_0_2_192 aEmR_0_2_192 true true 0 36028797018963968 (shiftsFor 3 192 2) ((oNs3.values.drop 0).take 2000) = true := by decide
theorem hASh_0_2_192_3_1 : shiftsInBandOK 2000003 524287 aEm_0_2_192 aEm2_0_2_192 aEmR_0_2_192 true true 0 36028797018963968 (shiftsFor 3 192 2) ((oNs3.values.drop 2000).take 2000) = true := by decide
theorem hASh_0_2_192_3_2 : shiftsInBandOK 2000003 524287 aEm_0_2_192 aEm2_0_2_192 aEmR_0_2_192 true true 0 36028797018963968 (shiftsFor 3 192 2) ((oNs3.values.drop 4000).take 2000) = true := by decide
theorem hASh_0_2_192_3_3 : shiftsInBandOK 2000003 524287 aEm_0_2_192 aEm2_0_2_192 aEmR_0_2_192 true true 0 36028797018963968 (shiftsFor 3 192 2) ((oNs3.values.drop 6000).take 2000) = true := by decide
theorem hASh_0_2_192_3_4 : shiftsInBandOK 2000003 524287 aEm_0_2_192 aEm2_0_2_192 aEmR_0_2_192 true true 0 36028797018963968 (shiftsFor 3 192 2) ((oNs3.values.drop 8000).take 2000) = true := by decide
theorem hASh_0_2_192_9_0 : shiftsInBandOK 2000003 524287 aEm_0_2_192 aEm2_0_2_192 aEmR_0_2_192 true true 0 36028797018963968 (shiftsFor 9 192 2) oNs9.values = true := by decide
theorem hASh_0_2_192_21_0 : shiftsInBandOK 2000003 524287 aEm_0_2_192 aEm2_0_2_192 aEmR_0_2_192 true true 0 36028797018963968 (shiftsFor 21 192 2) oNs21.values = true := by decide
theorem hASh_0_2_192_27_0 : shiftsInBandOK 2000003 524287 aEm_0_2_192 aEm2_0_2_192 aEmR_0_2_192 true true 0 36028797018963968 (shiftsFor 27 192 2) ((oNs27.values.drop 0).take 2000) = true := by decide
end JSP000780.Finite
