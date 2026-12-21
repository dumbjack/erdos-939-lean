module
public import Erdos939.ONsO4_0
public import Erdos939.ONsO4_1
public import Erdos939.ONsO4_2
public import Erdos939.ONsO4_3
public import Erdos939.ONsO4_4
public import Erdos939.ONsO4_5
public import Erdos939.ONsO4_6
public import Erdos939.ONsO4_7

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def oNsOrb4 : Nat → SearchTree
  | 7 => oNs7
  | 11 => oNs11
  | 13 => oNs13
  | 29 => oNs29
  | 37 => oNs37
  | 41 => oNs41
  | 43 => oNs43
  | 59 => oNs59
  | 67 => oNs67
  | 71 => oNs71
  | 73 => oNs73
  | 89 => oNs89
  | 97 => oNs97
  | 101 => oNs101
  | 103 => oNs103
  | 119 => oNs119
  | 127 => oNs127
  | 131 => oNs131
  | 133 => oNs133
  | 149 => oNs149
  | 157 => oNs157
  | 161 => oNs161
  | 163 => oNs163
  | 179 => oNs179
  | 187 => oNs187
  | 191 => oNs191
  | 193 => oNs193
  | 209 => oNs209
  | 217 => oNs217
  | 221 => oNs221
  | 223 => oNs223
  | 239 => oNs239
  | _ => SearchTree.empty
end JSP000780.Finite
