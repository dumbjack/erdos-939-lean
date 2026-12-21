module
public import Erdos939.ONsO1_0
public import Erdos939.ONsO1_1
public import Erdos939.ONsO1_2
public import Erdos939.ONsO1_3

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def oNsOrb1 : Nat → SearchTree
  | 5 => oNs5
  | 25 => oNs25
  | 35 => oNs35
  | 55 => oNs55
  | 65 => oNs65
  | 85 => oNs85
  | 95 => oNs95
  | 115 => oNs115
  | 125 => oNs125
  | 145 => oNs145
  | 155 => oNs155
  | 175 => oNs175
  | 185 => oNs185
  | 205 => oNs205
  | 215 => oNs215
  | 235 => oNs235
  | _ => SearchTree.empty
end JSP000780.Finite
