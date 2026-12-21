module
public import Erdos939.Mask51EvenMask
public import Erdos939.Mask51Odd1
public import Erdos939.Mask51Odd3
public import Erdos939.Mask51Odd5
public import Erdos939.Mask51Odd7
public import Erdos939.Mask51Odd9
public import Erdos939.Mask51Odd11
public import Erdos939.Mask51Odd13
public import Erdos939.Mask51Odd15
public import Erdos939.Mask51Odd17
public import Erdos939.Mask51Odd19
public import Erdos939.Mask51Odd21
public import Erdos939.Mask51Odd23
public import Erdos939.Mask51Odd25
public import Erdos939.Mask51Odd27
public import Erdos939.Mask51Odd29
public import Erdos939.Mask51Odd31

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51O : Nat → SearchTree
  | 1 => m51O1
  | 3 => m51O3
  | 5 => m51O5
  | 7 => m51O7
  | 9 => m51O9
  | 11 => m51O11
  | 13 => m51O13
  | 15 => m51O15
  | 17 => m51O17
  | 19 => m51O19
  | 21 => m51O21
  | 23 => m51O23
  | 25 => m51O25
  | 27 => m51O27
  | 29 => m51O29
  | 31 => m51O31
  | _ => .empty

end JSP000780.Finite
