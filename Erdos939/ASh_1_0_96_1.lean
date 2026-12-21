module
public import Erdos939.A2_1_0_0
public import Erdos939.AF_1_0_96
public import Erdos939.AR_1_0_96
public import Erdos939.OSq81

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_1_0_96_81_0 : shiftsInBandOK 2000003 524287 aEm_1_0_96 aEm2_1_0_96 aEmR_1_0_96 true true 36028797018963968 4611686018427387904 (shiftsFor 81 96 0) ((oSq81.values.drop 0).take 2000) = true := by decide
end JSP000780.Finite
