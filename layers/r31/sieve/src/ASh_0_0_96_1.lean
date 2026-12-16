import A2_0_0_0
import AF_0_0_96
import AR_0_0_96
import OSq129
import OSq201
import OSq81
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_0_0_96_81_0 : shiftsInBandOK 2000003 524287 aEm_0_0_96 aEm2_0_0_96 aEmR_0_0_96 true true 0 36028797018963968 (shiftsFor 81 96 0) ((oSq81.values.drop 0).take 2000) = true := by decide
theorem hASh_0_0_96_81_1 : shiftsInBandOK 2000003 524287 aEm_0_0_96 aEm2_0_0_96 aEmR_0_0_96 true true 0 36028797018963968 (shiftsFor 81 96 0) ((oSq81.values.drop 2000).take 2000) = true := by decide
theorem hASh_0_0_96_81_2 : shiftsInBandOK 2000003 524287 aEm_0_0_96 aEm2_0_0_96 aEmR_0_0_96 true true 0 36028797018963968 (shiftsFor 81 96 0) ((oSq81.values.drop 4000).take 2000) = true := by decide
theorem hASh_0_0_96_81_3 : shiftsInBandOK 2000003 524287 aEm_0_0_96 aEm2_0_0_96 aEmR_0_0_96 true true 0 36028797018963968 (shiftsFor 81 96 0) ((oSq81.values.drop 6000).take 2000) = true := by decide
theorem hASh_0_0_96_81_4 : shiftsInBandOK 2000003 524287 aEm_0_0_96 aEm2_0_0_96 aEmR_0_0_96 true true 0 36028797018963968 (shiftsFor 81 96 0) ((oSq81.values.drop 8000).take 2000) = true := by decide
theorem hASh_0_0_96_81_5 : shiftsInBandOK 2000003 524287 aEm_0_0_96 aEm2_0_0_96 aEmR_0_0_96 true true 0 36028797018963968 (shiftsFor 81 96 0) ((oSq81.values.drop 10000).take 2000) = true := by decide
theorem hASh_0_0_96_129_0 : shiftsInBandOK 2000003 524287 aEm_0_0_96 aEm2_0_0_96 aEmR_0_0_96 true true 0 36028797018963968 (shiftsFor 129 96 0) oSq129.values = true := by decide
theorem hASh_0_0_96_201_0 : shiftsInBandOK 2000003 524287 aEm_0_0_96 aEm2_0_0_96 aEmR_0_0_96 true true 0 36028797018963968 (shiftsFor 201 96 0) oSq201.values = true := by decide
end JSP000780.Finite
