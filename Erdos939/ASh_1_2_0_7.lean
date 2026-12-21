module
public import Erdos939.A2_1_2_0
public import Erdos939.AF_1_2_0
public import Erdos939.AR_1_2_0
public import Erdos939.ONsO0_1

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_1_2_0_135_1 : shiftsInBandOK 2000003 524287 aEm_1_2_0 aEm2_1_2_0 aEmR_1_2_0 true true 36028797018963968 4611686018427387904 (shiftsFor 135 0 2) ((oNs135.values.drop 2000).take 2000) = true := by decide
end JSP000780.Finite
