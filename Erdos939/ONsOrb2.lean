module
public import Erdos939.ONsO2_0
public import Erdos939.ONsO2_1
public import Erdos939.ONsO2_2
public import Erdos939.ONsO2_3
public import Erdos939.ONsO2_4
public import Erdos939.ONsO2_5
public import Erdos939.ONsO2_6
public import Erdos939.ONsO2_7

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def oNsOrb2 : Nat → SearchTree
  | 3 => oNs3
  | 9 => oNs9
  | 21 => oNs21
  | 27 => oNs27
  | 33 => oNs33
  | 39 => oNs39
  | 51 => oNs51
  | 57 => oNs57
  | 63 => oNs63
  | 69 => oNs69
  | 81 => oNs81
  | 87 => oNs87
  | 93 => oNs93
  | 99 => oNs99
  | 111 => oNs111
  | 117 => oNs117
  | 123 => oNs123
  | 129 => oNs129
  | 141 => oNs141
  | 147 => oNs147
  | 153 => oNs153
  | 159 => oNs159
  | 171 => oNs171
  | 177 => oNs177
  | 183 => oNs183
  | 189 => oNs189
  | 201 => oNs201
  | 207 => oNs207
  | 213 => oNs213
  | 219 => oNs219
  | 231 => oNs231
  | 237 => oNs237
  | _ => SearchTree.empty
end JSP000780.Finite
