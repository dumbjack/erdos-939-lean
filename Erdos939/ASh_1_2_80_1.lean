module
public import Erdos939.A2_1_2_1
public import Erdos939.AF_1_2_80
public import Erdos939.AR_1_2_80
public import Erdos939.ONsO1_0
public import Erdos939.ONsO1_1

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_1_2_80_5_1 : shiftsInBandOK 2000003 524287 aEm_1_2_80 aEm2_1_2_80 aEmR_1_2_80 true true 36028797018963968 4611686018427387904 (shiftsFor 5 80 2) ((oNs5.values.drop 2000).take 2000) = true := by decide
theorem hASh_1_2_80_5_2 : shiftsInBandOK 2000003 524287 aEm_1_2_80 aEm2_1_2_80 aEmR_1_2_80 true true 36028797018963968 4611686018427387904 (shiftsFor 5 80 2) ((oNs5.values.drop 4000).take 2000) = true := by decide
theorem hASh_1_2_80_25_0 : shiftsInBandOK 2000003 524287 aEm_1_2_80 aEm2_1_2_80 aEmR_1_2_80 true true 36028797018963968 4611686018427387904 (shiftsFor 25 80 2) oNs25.values = true := by decide
theorem hASh_1_2_80_35_0 : shiftsInBandOK 2000003 524287 aEm_1_2_80 aEm2_1_2_80 aEmR_1_2_80 true true 36028797018963968 4611686018427387904 (shiftsFor 35 80 2) oNs35.values = true := by decide
theorem hASh_1_2_80_55_0 : shiftsInBandOK 2000003 524287 aEm_1_2_80 aEm2_1_2_80 aEmR_1_2_80 true true 36028797018963968 4611686018427387904 (shiftsFor 55 80 2) oNs55.values = true := by decide
theorem hASh_1_2_80_65_0 : shiftsInBandOK 2000003 524287 aEm_1_2_80 aEm2_1_2_80 aEmR_1_2_80 true true 36028797018963968 4611686018427387904 (shiftsFor 65 80 2) oNs65.values = true := by decide
theorem hASh_1_2_80_85_0 : shiftsInBandOK 2000003 524287 aEm_1_2_80 aEm2_1_2_80 aEmR_1_2_80 true true 36028797018963968 4611686018427387904 (shiftsFor 85 80 2) oNs85.values = true := by decide
theorem hASh_1_2_80_95_0 : shiftsInBandOK 2000003 524287 aEm_1_2_80 aEm2_1_2_80 aEmR_1_2_80 true true 36028797018963968 4611686018427387904 (shiftsFor 95 80 2) oNs95.values = true := by decide
end JSP000780.Finite
