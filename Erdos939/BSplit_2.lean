module
public import Erdos939.BT_0_0_1
public import Erdos939.OSq81

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBS_0_0_81 : bandSplitOK 0 36028797018963968 bT_0_0_81 oSq81.values = true := by decide
end JSP000780.Finite
