module
public import Erdos939.ONsO3_0
public import Erdos939.ONsO3_1
public import Erdos939.ONsO3_2
public import Erdos939.ONsO3_3
public import Erdos939.ONsO3_4
public import Erdos939.ONsO3_5
public import Erdos939.ONsO3_6
public import Erdos939.ONsO3_7

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def oNsOrb3 : Nat → SearchTree
  | 1 => oNs1
  | 17 => oNs17
  | 19 => oNs19
  | 23 => oNs23
  | 31 => oNs31
  | 47 => oNs47
  | 49 => oNs49
  | 53 => oNs53
  | 61 => oNs61
  | 77 => oNs77
  | 79 => oNs79
  | 83 => oNs83
  | 91 => oNs91
  | 107 => oNs107
  | 109 => oNs109
  | 113 => oNs113
  | 121 => oNs121
  | 137 => oNs137
  | 139 => oNs139
  | 143 => oNs143
  | 151 => oNs151
  | 167 => oNs167
  | 169 => oNs169
  | 173 => oNs173
  | 181 => oNs181
  | 197 => oNs197
  | 199 => oNs199
  | 203 => oNs203
  | 211 => oNs211
  | 227 => oNs227
  | 229 => oNs229
  | 233 => oNs233
  | _ => SearchTree.empty
end JSP000780.Finite
