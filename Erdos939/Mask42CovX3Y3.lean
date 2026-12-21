module
public import Erdos939.Mask42Data

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

theorem m42cX3Y3 : (List.range' 182 128).all (fun y => (fastXY 4398046511104 127 63 3 y).all (covered m42ev m42O)) = true := by decide

end JSP000780.Finite
