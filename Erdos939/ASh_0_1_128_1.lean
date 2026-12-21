module
public import Erdos939.A2_0_1_0
public import Erdos939.AF_0_1_128
public import Erdos939.AR_0_1_128
public import Erdos939.OSq1
public import Erdos939.OSq121
public import Erdos939.OSq169
public import Erdos939.OSq49

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_0_1_128_1_8 : shiftsInBandOK 2000003 524287 aEm_0_1_128 aEm2_0_1_128 aEmR_0_1_128 true true 0 36028797018963968 (shiftsFor 1 128 1) ((oSq1.values.drop 16000).take 2000) = true := by decide
theorem hASh_0_1_128_1_9 : shiftsInBandOK 2000003 524287 aEm_0_1_128 aEm2_0_1_128 aEmR_0_1_128 true true 0 36028797018963968 (shiftsFor 1 128 1) ((oSq1.values.drop 18000).take 2000) = true := by decide
theorem hASh_0_1_128_1_10 : shiftsInBandOK 2000003 524287 aEm_0_1_128 aEm2_0_1_128 aEmR_0_1_128 true true 0 36028797018963968 (shiftsFor 1 128 1) ((oSq1.values.drop 20000).take 2000) = true := by decide
theorem hASh_0_1_128_49_0 : shiftsInBandOK 2000003 524287 aEm_0_1_128 aEm2_0_1_128 aEmR_0_1_128 true true 0 36028797018963968 (shiftsFor 49 128 1) oSq49.values = true := by decide
theorem hASh_0_1_128_121_0 : shiftsInBandOK 2000003 524287 aEm_0_1_128 aEm2_0_1_128 aEmR_0_1_128 true true 0 36028797018963968 (shiftsFor 121 128 1) oSq121.values = true := by decide
theorem hASh_0_1_128_169_0 : shiftsInBandOK 2000003 524287 aEm_0_1_128 aEm2_0_1_128 aEmR_0_1_128 true true 0 36028797018963968 (shiftsFor 169 128 1) oSq169.values = true := by decide
end JSP000780.Finite
