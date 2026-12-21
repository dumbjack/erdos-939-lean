module
public import Erdos939.BT_0_1_0
public import Erdos939.ONsO0_0
public import Erdos939.ONsO1_0
public import Erdos939.ONsO2_0
public import Erdos939.ONsO4_0

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBS_1_0_5 : bandSplitOK 0 36028797018963968 bT_0_1_5 oNs5.values = true := by decide
theorem hBS_1_0_7 : bandSplitOK 0 36028797018963968 bT_0_1_7 oNs7.values = true := by decide
theorem hBS_1_0_9 : bandSplitOK 0 36028797018963968 bT_0_1_9 oNs9.values = true := by decide
theorem hBS_1_0_11 : bandSplitOK 0 36028797018963968 bT_0_1_11 oNs11.values = true := by decide
theorem hBS_1_0_13 : bandSplitOK 0 36028797018963968 bT_0_1_13 oNs13.values = true := by decide
theorem hBS_1_0_15 : bandSplitOK 0 36028797018963968 bT_0_1_15 oNs15.values = true := by decide
end JSP000780.Finite
