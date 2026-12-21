module
public import Erdos939.A2_2_2_1
public import Erdos939.AF_2_2_80
public import Erdos939.ONsO1_1
public import Erdos939.ONsO1_2

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_2_2_80_65_0 : shiftsInBandOK 2000003 524287 aEm_2_2_80 aEm2_2_2_80 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 65 80 2) oNs65.values = true := by decide
theorem hASh_2_2_80_85_0 : shiftsInBandOK 2000003 524287 aEm_2_2_80 aEm2_2_2_80 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 85 80 2) oNs85.values = true := by decide
theorem hASh_2_2_80_95_0 : shiftsInBandOK 2000003 524287 aEm_2_2_80 aEm2_2_2_80 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 95 80 2) oNs95.values = true := by decide
theorem hASh_2_2_80_115_0 : shiftsInBandOK 2000003 524287 aEm_2_2_80 aEm2_2_2_80 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 115 80 2) oNs115.values = true := by decide
theorem hASh_2_2_80_125_0 : shiftsInBandOK 2000003 524287 aEm_2_2_80 aEm2_2_2_80 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 125 80 2) ((oNs125.values.drop 0).take 2000) = true := by decide
theorem hASh_2_2_80_125_1 : shiftsInBandOK 2000003 524287 aEm_2_2_80 aEm2_2_2_80 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 125 80 2) ((oNs125.values.drop 2000).take 2000) = true := by decide
theorem hASh_2_2_80_145_0 : shiftsInBandOK 2000003 524287 aEm_2_2_80 aEm2_2_2_80 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 145 80 2) oNs145.values = true := by decide
theorem hASh_2_2_80_155_0 : shiftsInBandOK 2000003 524287 aEm_2_2_80 aEm2_2_2_80 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 155 80 2) oNs155.values = true := by decide
end JSP000780.Finite
