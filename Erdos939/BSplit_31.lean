module
public import Erdos939.BT_2_0_4
public import Erdos939.BT_2_0_5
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

theorem hBS_0_2_105 : bandSplitOK 461168601842738791 32792506922539074408 bT_2_0_105 oSq105.values = true := by decide
theorem hBS_0_2_121 : bandSplitOK 461168601842738791 32792506922539074408 bT_2_0_121 oSq121.values = true := by decide
theorem hBS_0_2_129 : bandSplitOK 461168601842738791 32792506922539074408 bT_2_0_129 oSq129.values = true := by decide
theorem hBS_0_2_145 : bandSplitOK 461168601842738791 32792506922539074408 bT_2_0_145 oSq145.values = true := by decide
end JSP000780.Finite
