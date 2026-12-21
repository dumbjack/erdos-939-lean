module
public import Erdos939.BT_0_0_2
public import Erdos939.BT_0_1_0
public import Erdos939.ONsO3_0
public import Erdos939.OSq169
public import Erdos939.OSq201
public import Erdos939.OSq225

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBS_0_0_169 : bandSplitOK 0 36028797018963968 bT_0_0_169 oSq169.values = true := by decide
theorem hBS_0_0_201 : bandSplitOK 0 36028797018963968 bT_0_0_201 oSq201.values = true := by decide
theorem hBS_0_0_225 : bandSplitOK 0 36028797018963968 bT_0_0_225 oSq225.values = true := by decide
theorem hBS_1_0_1 : bandSplitOK 0 36028797018963968 bT_0_1_1 oNs1.values = true := by decide
end JSP000780.Finite
