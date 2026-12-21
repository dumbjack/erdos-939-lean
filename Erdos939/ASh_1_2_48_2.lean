module
public import Erdos939.A2_1_2_0
public import Erdos939.AF_1_2_48
public import Erdos939.AR_1_2_48
public import Erdos939.ONsO2_0
public import Erdos939.ONsO2_1
public import Erdos939.ONsO2_2

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_1_2_48_27_2 : shiftsInBandOK 2000003 524287 aEm_1_2_48 aEm2_1_2_48 aEmR_1_2_48 true true 36028797018963968 4611686018427387904 (shiftsFor 27 48 2) ((oNs27.values.drop 4000).take 2000) = true := by decide
theorem hASh_1_2_48_33_0 : shiftsInBandOK 2000003 524287 aEm_1_2_48 aEm2_1_2_48 aEmR_1_2_48 true true 36028797018963968 4611686018427387904 (shiftsFor 33 48 2) oNs33.values = true := by decide
theorem hASh_1_2_48_39_0 : shiftsInBandOK 2000003 524287 aEm_1_2_48 aEm2_1_2_48 aEmR_1_2_48 true true 36028797018963968 4611686018427387904 (shiftsFor 39 48 2) oNs39.values = true := by decide
theorem hASh_1_2_48_51_0 : shiftsInBandOK 2000003 524287 aEm_1_2_48 aEm2_1_2_48 aEmR_1_2_48 true true 36028797018963968 4611686018427387904 (shiftsFor 51 48 2) oNs51.values = true := by decide
theorem hASh_1_2_48_57_0 : shiftsInBandOK 2000003 524287 aEm_1_2_48 aEm2_1_2_48 aEmR_1_2_48 true true 36028797018963968 4611686018427387904 (shiftsFor 57 48 2) oNs57.values = true := by decide
theorem hASh_1_2_48_63_0 : shiftsInBandOK 2000003 524287 aEm_1_2_48 aEm2_1_2_48 aEmR_1_2_48 true true 36028797018963968 4611686018427387904 (shiftsFor 63 48 2) oNs63.values = true := by decide
theorem hASh_1_2_48_69_0 : shiftsInBandOK 2000003 524287 aEm_1_2_48 aEm2_1_2_48 aEmR_1_2_48 true true 36028797018963968 4611686018427387904 (shiftsFor 69 48 2) oNs69.values = true := by decide
theorem hASh_1_2_48_81_0 : shiftsInBandOK 2000003 524287 aEm_1_2_48 aEm2_1_2_48 aEmR_1_2_48 true true 36028797018963968 4611686018427387904 (shiftsFor 81 48 2) oNs81.values = true := by decide
end JSP000780.Finite
