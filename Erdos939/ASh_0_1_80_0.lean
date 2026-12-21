module
public import Erdos939.A2_0_1_0
public import Erdos939.AF_0_1_80
public import Erdos939.AR_0_1_80
public import Erdos939.OSq145
public import Erdos939.OSq25

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_0_1_80_25_0 : shiftsInBandOK 2000003 524287 aEm_0_1_80 aEm2_0_1_80 aEmR_0_1_80 true true 0 36028797018963968 (shiftsFor 25 80 1) ((oSq25.values.drop 0).take 2000) = true := by decide
theorem hASh_0_1_80_25_1 : shiftsInBandOK 2000003 524287 aEm_0_1_80 aEm2_0_1_80 aEmR_0_1_80 true true 0 36028797018963968 (shiftsFor 25 80 1) ((oSq25.values.drop 2000).take 2000) = true := by decide
theorem hASh_0_1_80_145_0 : shiftsInBandOK 2000003 524287 aEm_0_1_80 aEm2_0_1_80 aEmR_0_1_80 true true 0 36028797018963968 (shiftsFor 145 80 1) ((oSq145.values.drop 0).take 2000) = true := by decide
theorem hASh_0_1_80_145_1 : shiftsInBandOK 2000003 524287 aEm_0_1_80 aEm2_0_1_80 aEmR_0_1_80 true true 0 36028797018963968 (shiftsFor 145 80 1) ((oSq145.values.drop 2000).take 2000) = true := by decide
theorem hASh_0_1_80_145_2 : shiftsInBandOK 2000003 524287 aEm_0_1_80 aEm2_0_1_80 aEmR_0_1_80 true true 0 36028797018963968 (shiftsFor 145 80 1) ((oSq145.values.drop 4000).take 2000) = true := by decide
end JSP000780.Finite
