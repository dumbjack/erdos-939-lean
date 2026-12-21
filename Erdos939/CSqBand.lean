module
public import Erdos939.CT_0_0_0
public import Erdos939.CT_0_0_1
public import Erdos939.CT_1_0_0
public import Erdos939.CT_1_0_1
public import Erdos939.CT_1_0_2
public import Erdos939.CT_2_0_0
public import Erdos939.CT_2_0_1
public import Erdos939.CT_2_0_2

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def cSqBand : Nat → Nat → SearchTree
  | 0, 1 => cT_0_0_1
  | 0, 9 => cT_0_0_9
  | 0, 25 => cT_0_0_25
  | 0, 49 => cT_0_0_49
  | 0, 81 => cT_0_0_81
  | 0, 105 => cT_0_0_105
  | 0, 121 => cT_0_0_121
  | 0, 129 => cT_0_0_129
  | 0, 145 => cT_0_0_145
  | 0, 201 => cT_0_0_201
  | 0, 225 => cT_0_0_225
  | 1, 1 => cT_1_0_1
  | 1, 9 => cT_1_0_9
  | 1, 25 => cT_1_0_25
  | 1, 81 => cT_1_0_81
  | 1, 105 => cT_1_0_105
  | 1, 145 => cT_1_0_145
  | 1, 225 => cT_1_0_225
  | 2, 1 => cT_2_0_1
  | 2, 81 => cT_2_0_81
  | 2, 145 => cT_2_0_145
  | 2, 225 => cT_2_0_225
  | _, _ => SearchTree.empty
end JSP000780.Finite
