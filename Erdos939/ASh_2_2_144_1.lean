module
public import Erdos939.A2_2_2_1
public import Erdos939.AF_2_2_144
public import Erdos939.ONsO2_0
public import Erdos939.ONsO2_1
public import Erdos939.ONsO2_2

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hASh_2_2_144_27_1 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 27 144 2) ((oNs27.values.drop 2000).take 2000) = true := by decide
theorem hASh_2_2_144_27_2 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 27 144 2) ((oNs27.values.drop 4000).take 2000) = true := by decide
theorem hASh_2_2_144_33_0 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 33 144 2) oNs33.values = true := by decide
theorem hASh_2_2_144_39_0 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 39 144 2) oNs39.values = true := by decide
theorem hASh_2_2_144_51_0 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 51 144 2) oNs51.values = true := by decide
theorem hASh_2_2_144_57_0 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 57 144 2) oNs57.values = true := by decide
theorem hASh_2_2_144_63_0 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 63 144 2) oNs63.values = true := by decide
theorem hASh_2_2_144_69_0 : shiftsInBandOK 2000003 524287 aEm_2_2_144 aEm2_2_2_144 0 true false 4611686018427387904 29513256230285166968 (shiftsFor 69 144 2) oNs69.values = true := by decide
end JSP000780.Finite
