import Mask42EvenMask

import Mask42Odd1

import Mask42Odd3

import Mask42Odd5

import Mask42Odd7

import Mask42Odd9

import Mask42Odd11

import Mask42Odd13

import Mask42Odd15

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

def m42O : Nat → SearchTree
  | 1 => m42O1
  | 3 => m42O3
  | 5 => m42O5
  | 7 => m42O7
  | 9 => m42O9
  | 11 => m42O11
  | 13 => m42O13
  | 15 => m42O15
  | _ => .empty

end JSP000780.Finite
