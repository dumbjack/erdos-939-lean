module
public import Erdos939.Mask42EvenMask
public import Erdos939.Mask42Odd1
public import Erdos939.Mask42Odd3
public import Erdos939.Mask42Odd5
public import Erdos939.Mask42Odd7
public import Erdos939.Mask42Odd9
public import Erdos939.Mask42Odd11
public import Erdos939.Mask42Odd13
public import Erdos939.Mask42Odd15

@[expose] public section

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
