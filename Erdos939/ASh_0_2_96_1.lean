module
public import Erdos939.A2_0_2_1
public import Erdos939.AF_0_2_96
public import Erdos939.AR_0_2_96
public import Erdos939.ONsO2_0
public import Erdos939.ONsO2_1
public import Erdos939.ONsO2_2

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_0_2_96_27_1 : shiftsInBandOK 2000003 524287 aEm_0_2_96 aEm2_0_2_96 aEmR_0_2_96 true true 0 36028797018963968 (shiftsFor 27 96 2) ((oNs27.values.drop 2000).take 2000) = true := by decide
theorem hASh_0_2_96_27_2 : shiftsInBandOK 2000003 524287 aEm_0_2_96 aEm2_0_2_96 aEmR_0_2_96 true true 0 36028797018963968 (shiftsFor 27 96 2) ((oNs27.values.drop 4000).take 2000) = true := by decide
theorem hASh_0_2_96_33_0 : shiftsInBandOK 2000003 524287 aEm_0_2_96 aEm2_0_2_96 aEmR_0_2_96 true true 0 36028797018963968 (shiftsFor 33 96 2) oNs33.values = true := by decide
theorem hASh_0_2_96_39_0 : shiftsInBandOK 2000003 524287 aEm_0_2_96 aEm2_0_2_96 aEmR_0_2_96 true true 0 36028797018963968 (shiftsFor 39 96 2) oNs39.values = true := by decide
theorem hASh_0_2_96_51_0 : shiftsInBandOK 2000003 524287 aEm_0_2_96 aEm2_0_2_96 aEmR_0_2_96 true true 0 36028797018963968 (shiftsFor 51 96 2) oNs51.values = true := by decide
theorem hASh_0_2_96_57_0 : shiftsInBandOK 2000003 524287 aEm_0_2_96 aEm2_0_2_96 aEmR_0_2_96 true true 0 36028797018963968 (shiftsFor 57 96 2) oNs57.values = true := by decide
theorem hASh_0_2_96_63_0 : shiftsInBandOK 2000003 524287 aEm_0_2_96 aEm2_0_2_96 aEmR_0_2_96 true true 0 36028797018963968 (shiftsFor 63 96 2) oNs63.values = true := by decide
theorem hASh_0_2_96_69_0 : shiftsInBandOK 2000003 524287 aEm_0_2_96 aEm2_0_2_96 aEmR_0_2_96 true true 0 36028797018963968 (shiftsFor 69 96 2) oNs69.values = true := by decide
end JSP000780.Finite
