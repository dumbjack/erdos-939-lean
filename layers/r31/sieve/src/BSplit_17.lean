import BT_1_0_4
import BT_1_0_5
import OSq105
import OSq121
import OSq129
import OSq145
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBS_0_1_105 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_105 oSq105.values = true := by decide
theorem hBS_0_1_121 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_121 oSq121.values = true := by decide
theorem hBS_0_1_129 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_129 oSq129.values = true := by decide
theorem hBS_0_1_145 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_145 oSq145.values = true := by decide
end JSP000780.Finite
