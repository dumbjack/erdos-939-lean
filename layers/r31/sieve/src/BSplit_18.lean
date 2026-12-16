import BT_1_0_5
import BT_1_0_6
import BT_1_1_0
import ONsO3_0
import OSq169
import OSq201
import OSq225
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBS_0_1_169 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_169 oSq169.values = true := by decide
theorem hBS_0_1_201 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_201 oSq201.values = true := by decide
theorem hBS_0_1_225 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_225 oSq225.values = true := by decide
theorem hBS_1_1_1 : bandSplitOK 360287970189640 4611686018427387904 bT_1_1_1 oNs1.values = true := by decide
end JSP000780.Finite
