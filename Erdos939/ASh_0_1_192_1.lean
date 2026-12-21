module
public import Erdos939.A2_0_1_1
public import Erdos939.AF_0_1_192
public import Erdos939.AR_0_1_192
public import Erdos939.OSq129
public import Erdos939.OSq201
public import Erdos939.OSq81

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_0_1_192_81_4 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 81 192 1) ((oSq81.values.drop 8000).take 2000) = true := by decide
theorem hASh_0_1_192_81_5 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 81 192 1) ((oSq81.values.drop 10000).take 2000) = true := by decide
theorem hASh_0_1_192_129_0 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 129 192 1) oSq129.values = true := by decide
theorem hASh_0_1_192_201_0 : shiftsInBandOK 2000003 524287 aEm_0_1_192 aEm2_0_1_192 aEmR_0_1_192 true true 0 36028797018963968 (shiftsFor 201 192 1) oSq201.values = true := by decide
end JSP000780.Finite
