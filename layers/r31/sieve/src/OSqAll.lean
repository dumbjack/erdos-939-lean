import OSq1
import OSq9
import OSq25
import OSq49
import OSq81
import OSq105
import OSq121
import OSq129
import OSq145
import OSq169
import OSq201
import OSq225
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def oSqAll : Nat → SearchTree
  | 1 => oSq1
  | 9 => oSq9
  | 25 => oSq25
  | 49 => oSq49
  | 81 => oSq81
  | 105 => oSq105
  | 121 => oSq121
  | 129 => oSq129
  | 145 => oSq145
  | 169 => oSq169
  | 201 => oSq201
  | 225 => oSq225
  | _ => SearchTree.empty
theorem oSqAll_has_mem {r n : Nat} (h : (oSqAll r).has n = true) : r ∈ [1,9,25,49,81,105,121,129,145,169,201,225] := by
  unfold oSqAll at h
  split at h
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact False.elim (Bool.false_ne_true h)

end JSP000780.Finite
