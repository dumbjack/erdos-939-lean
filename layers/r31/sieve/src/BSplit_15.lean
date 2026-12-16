import BT_1_0_1
import BT_1_0_2
import OSq25
import OSq49
import OSq9
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBS_0_1_9 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_9 oSq9.values = true := by decide
theorem hBS_0_1_25 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_25 oSq25.values = true := by decide
theorem hBS_0_1_49 : bandSplitOK 360287970189640 4611686018427387904 bT_1_0_49 oSq49.values = true := by decide
end JSP000780.Finite
