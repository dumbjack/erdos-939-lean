module
public import Erdos939.A2_2_2_1
public import Erdos939.AF_2_2_144
public import Erdos939.ONsO2_0

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_2_2_144_3_0 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 3 144 2) ((oNs3.values.drop 0).take 2000) = true := by decide
theorem hASh_2_2_144_3_1 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 3 144 2) ((oNs3.values.drop 2000).take 2000) = true := by decide
theorem hASh_2_2_144_3_2 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 3 144 2) ((oNs3.values.drop 4000).take 2000) = true := by decide
theorem hASh_2_2_144_3_3 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 3 144 2) ((oNs3.values.drop 6000).take 2000) = true := by decide
theorem hASh_2_2_144_3_4 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 3 144 2) ((oNs3.values.drop 8000).take 2000) = true := by decide
theorem hASh_2_2_144_9_0 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 9 144 2) oNs9.values = true := by decide
theorem hASh_2_2_144_21_0 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 21 144 2) oNs21.values = true := by decide
theorem hASh_2_2_144_27_0 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 27 144 2) ((oNs27.values.drop 0).take 2000) = true := by decide
end JSP000780.Finite
