module
public import Erdos939.A2_0_2_2
public import Erdos939.AF_0_2_160
public import Erdos939.AR_0_2_160
public import Erdos939.ONsO1_3

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_0_2_160_205_0 : shiftsInBandOK 2000003 524287 aEm_0_2_160 aEm2_0_2_160 aEmR_0_2_160 true true 0 36028797018963968 (shiftsFor 205 160 2) oNs205.values = true := by decide
theorem hASh_0_2_160_215_0 : shiftsInBandOK 2000003 524287 aEm_0_2_160 aEm2_0_2_160 aEmR_0_2_160 true true 0 36028797018963968 (shiftsFor 215 160 2) oNs215.values = true := by decide
theorem hASh_0_2_160_235_0 : shiftsInBandOK 2000003 524287 aEm_0_2_160 aEm2_0_2_160 aEmR_0_2_160 true true 0 36028797018963968 (shiftsFor 235 160 2) oNs235.values = true := by decide
end JSP000780.Finite
