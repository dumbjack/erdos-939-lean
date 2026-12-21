module
public import Erdos939.A2_1_1_0
public import Erdos939.AF_1_1_128
public import Erdos939.AR_1_1_128
public import Erdos939.OSq1

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_1_1_128_1_0 : shiftsInBandOK 2000003 524287 aEm_1_1_128 aEm2_1_1_128 aEmR_1_1_128 true true 36028797018963968 4611686018427387904 (shiftsFor 1 128 1) ((oSq1.values.drop 0).take 2000) = true := by decide
end JSP000780.Finite
