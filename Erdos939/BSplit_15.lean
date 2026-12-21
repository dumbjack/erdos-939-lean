module
public import Erdos939.BT_1_0_1
public import Erdos939.BT_1_0_2
public import Erdos939.OSq25
public import Erdos939.OSq49
public import Erdos939.OSq9

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBS_0_1_9 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_9 oSq9.values = true := by decide
theorem hBS_0_1_25 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_25 oSq25.values = true := by decide
theorem hBS_0_1_49 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_49 oSq49.values = true := by decide
end JSP000780.Finite
