module
public import Erdos939.A2_1_0_0
public import Erdos939.AF_1_0_16
public import Erdos939.AR_1_0_16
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

theorem hASh_1_0_16_1_10 : shiftsInBandOK 2000003 524287 aEm_1_0_16 aEm2_1_0_16 aEmR_1_0_16 true true 36028797018963968 4611686018427387904 (shiftsFor 1 16 0) ((oSq1.values.drop 20000).take 2000) = true := by decide
theorem hASh_1_0_16_49_0 : shiftsInBandOK 2000003 524287 aEm_1_0_16 aEm2_1_0_16 aEmR_1_0_16 true true 36028797018963968 4611686018427387904 (shiftsFor 49 16 0) oSq49.values = true := by decide
theorem hASh_1_0_16_121_0 : shiftsInBandOK 2000003 524287 aEm_1_0_16 aEm2_1_0_16 aEmR_1_0_16 true true 36028797018963968 4611686018427387904 (shiftsFor 121 16 0) oSq121.values = true := by decide
theorem hASh_1_0_16_169_0 : shiftsInBandOK 2000003 524287 aEm_1_0_16 aEm2_1_0_16 aEmR_1_0_16 true true 36028797018963968 4611686018427387904 (shiftsFor 169 16 0) oSq169.values = true := by decide
end JSP000780.Finite
