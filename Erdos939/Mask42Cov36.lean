module
public import Erdos939.Mask42Data

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

theorem m42c36 : (List.range' 1243 128).all (fun x => (fastAt 4398046511104 337 127 63 x).all (covered m42ev m42O)) = true := by decide

end JSP000780.Finite
