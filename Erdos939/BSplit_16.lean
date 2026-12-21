module
public import Erdos939.BT_1_0_3
public import Erdos939.OSq81

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBS_0_1_81 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_81 oSq81.values = true := by decide
end JSP000780.Finite
