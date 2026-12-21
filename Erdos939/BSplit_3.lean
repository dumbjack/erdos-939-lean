module
public import Erdos939.BT_0_0_2
public import Erdos939.OSq105
public import Erdos939.OSq121
public import Erdos939.OSq129
public import Erdos939.OSq145

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBS_0_0_105 : bandSplitOK 0 36028797018963968 bT_0_0_105 oSq105.values = true := by decide
theorem hBS_0_0_121 : bandSplitOK 0 36028797018963968 bT_0_0_121 oSq121.values = true := by decide
theorem hBS_0_0_129 : bandSplitOK 0 36028797018963968 bT_0_0_129 oSq129.values = true := by decide
theorem hBS_0_0_145 : bandSplitOK 0 36028797018963968 bT_0_0_145 oSq145.values = true := by decide
end JSP000780.Finite
