module
public import Erdos939.Mask42Data

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

theorem m42bucket3 : bucketOK m42M m42bm3 m42K3 m42O3.values = true := by decide

end JSP000780.Finite
