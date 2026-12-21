module
public import Erdos939.A2_0_0_0
public import Erdos939.AF_0_0_144
public import Erdos939.AR_0_0_144
public import Erdos939.OSq81
public import Erdos939.OSq9

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_0_0_144_9_0 : shiftsInBandOK 2000003 524287 aEm_0_0_144 aEm2_0_0_144 aEmR_0_0_144 true true 0 36028797018963968 (shiftsFor 9 144 0) ((oSq9.values.drop 0).take 2000) = true := by decide
theorem hASh_0_0_144_9_1 : shiftsInBandOK 2000003 524287 aEm_0_0_144 aEm2_0_0_144 aEmR_0_0_144 true true 0 36028797018963968 (shiftsFor 9 144 0) ((oSq9.values.drop 2000).take 2000) = true := by decide
theorem hASh_0_0_144_9_2 : shiftsInBandOK 2000003 524287 aEm_0_0_144 aEm2_0_0_144 aEmR_0_0_144 true true 0 36028797018963968 (shiftsFor 9 144 0) ((oSq9.values.drop 4000).take 2000) = true := by decide
theorem hASh_0_0_144_9_3 : shiftsInBandOK 2000003 524287 aEm_0_0_144 aEm2_0_0_144 aEmR_0_0_144 true true 0 36028797018963968 (shiftsFor 9 144 0) ((oSq9.values.drop 6000).take 2000) = true := by decide
theorem hASh_0_0_144_81_0 : shiftsInBandOK 2000003 524287 aEm_0_0_144 aEm2_0_0_144 aEmR_0_0_144 true true 0 36028797018963968 (shiftsFor 81 144 0) ((oSq81.values.drop 0).take 2000) = true := by decide
theorem hASh_0_0_144_81_1 : shiftsInBandOK 2000003 524287 aEm_0_0_144 aEm2_0_0_144 aEmR_0_0_144 true true 0 36028797018963968 (shiftsFor 81 144 0) ((oSq81.values.drop 2000).take 2000) = true := by decide
theorem hASh_0_0_144_81_2 : shiftsInBandOK 2000003 524287 aEm_0_0_144 aEm2_0_0_144 aEmR_0_0_144 true true 0 36028797018963968 (shiftsFor 81 144 0) ((oSq81.values.drop 4000).take 2000) = true := by decide
theorem hASh_0_0_144_81_3 : shiftsInBandOK 2000003 524287 aEm_0_0_144 aEm2_0_0_144 aEmR_0_0_144 true true 0 36028797018963968 (shiftsFor 81 144 0) ((oSq81.values.drop 6000).take 2000) = true := by decide
end JSP000780.Finite
