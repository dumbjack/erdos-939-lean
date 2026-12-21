module
public import Erdos939.BT_2_1_2
public import Erdos939.BT_2_1_3
public import Erdos939.BT_2_1_4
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

theorem hBS_1_2_5 : bandSplitOK 461168601842738791 32792506922539074408 bT_2_1_5 oNs5.values = true := by decide
theorem hBS_1_2_7 : bandSplitOK 461168601842738791 32792506922539074408 bT_2_1_7 oNs7.values = true := by decide
theorem hBS_1_2_9 : bandSplitOK 461168601842738791 32792506922539074408 bT_2_1_9 oNs9.values = true := by decide
theorem hBS_1_2_11 : bandSplitOK 461168601842738791 32792506922539074408 bT_2_1_11 oNs11.values = true := by decide
theorem hBS_1_2_13 : bandSplitOK 461168601842738791 32792506922539074408 bT_2_1_13 oNs13.values = true := by decide
theorem hBS_1_2_15 : bandSplitOK 461168601842738791 32792506922539074408 bT_2_1_15 oNs15.values = true := by decide
end JSP000780.Finite
