module
public import Erdos939.BT_2_1_1
public import Erdos939.ONsO2_0

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBS_1_2_3 : bandSplitOK 461168601842738791 32792506922539074408 bT_2_1_3 oNs3.values = true := by decide
end JSP000780.Finite
