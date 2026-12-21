module
public import Erdos939.A2_0_2_1
public import Erdos939.AF_0_2_80
public import Erdos939.AR_0_2_80
public import Erdos939.ONsO1_1
public import Erdos939.ONsO1_2
public import Erdos939.ONsO1_3

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_0_2_80_95_0 : shiftsInBandOK 2000003 524287 aEm_0_2_80 aEm2_0_2_80 aEmR_0_2_80 true true 0 36028797018963968 (shiftsFor 95 80 2) oNs95.values = true := by decide
theorem hASh_0_2_80_115_0 : shiftsInBandOK 2000003 524287 aEm_0_2_80 aEm2_0_2_80 aEmR_0_2_80 true true 0 36028797018963968 (shiftsFor 115 80 2) oNs115.values = true := by decide
theorem hASh_0_2_80_125_0 : shiftsInBandOK 2000003 524287 aEm_0_2_80 aEm2_0_2_80 aEmR_0_2_80 true true 0 36028797018963968 (shiftsFor 125 80 2) ((oNs125.values.drop 0).take 2000) = true := by decide
theorem hASh_0_2_80_125_1 : shiftsInBandOK 2000003 524287 aEm_0_2_80 aEm2_0_2_80 aEmR_0_2_80 true true 0 36028797018963968 (shiftsFor 125 80 2) ((oNs125.values.drop 2000).take 2000) = true := by decide
theorem hASh_0_2_80_145_0 : shiftsInBandOK 2000003 524287 aEm_0_2_80 aEm2_0_2_80 aEmR_0_2_80 true true 0 36028797018963968 (shiftsFor 145 80 2) oNs145.values = true := by decide
theorem hASh_0_2_80_155_0 : shiftsInBandOK 2000003 524287 aEm_0_2_80 aEm2_0_2_80 aEmR_0_2_80 true true 0 36028797018963968 (shiftsFor 155 80 2) oNs155.values = true := by decide
theorem hASh_0_2_80_175_0 : shiftsInBandOK 2000003 524287 aEm_0_2_80 aEm2_0_2_80 aEmR_0_2_80 true true 0 36028797018963968 (shiftsFor 175 80 2) oNs175.values = true := by decide
theorem hASh_0_2_80_185_0 : shiftsInBandOK 2000003 524287 aEm_0_2_80 aEm2_0_2_80 aEmR_0_2_80 true true 0 36028797018963968 (shiftsFor 185 80 2) oNs185.values = true := by decide
end JSP000780.Finite
