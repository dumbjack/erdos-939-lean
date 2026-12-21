module
public import Erdos939.A2_2_2_2
public import Erdos939.AF_2_2_160
public import Erdos939.ONsO1_0
public import Erdos939.ONsO1_1

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_2_2_160_5_0 : shiftsInBandOK 2000003 524287 aEm_2_2_160 aEm2_2_2_160 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 5 160 2) ((oNs5.values.drop 0).take 2000) = true := by decide
theorem hASh_2_2_160_5_1 : shiftsInBandOK 2000003 524287 aEm_2_2_160 aEm2_2_2_160 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 5 160 2) ((oNs5.values.drop 2000).take 2000) = true := by decide
theorem hASh_2_2_160_5_2 : shiftsInBandOK 2000003 524287 aEm_2_2_160 aEm2_2_2_160 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 5 160 2) ((oNs5.values.drop 4000).take 2000) = true := by decide
theorem hASh_2_2_160_25_0 : shiftsInBandOK 2000003 524287 aEm_2_2_160 aEm2_2_2_160 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 25 160 2) oNs25.values = true := by decide
theorem hASh_2_2_160_35_0 : shiftsInBandOK 2000003 524287 aEm_2_2_160 aEm2_2_2_160 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 35 160 2) oNs35.values = true := by decide
theorem hASh_2_2_160_55_0 : shiftsInBandOK 2000003 524287 aEm_2_2_160 aEm2_2_2_160 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 55 160 2) oNs55.values = true := by decide
theorem hASh_2_2_160_65_0 : shiftsInBandOK 2000003 524287 aEm_2_2_160 aEm2_2_2_160 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 65 160 2) oNs65.values = true := by decide
end JSP000780.Finite
