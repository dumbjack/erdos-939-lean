module
public import Erdos939.Mask42Data

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

theorem m42bucket15 : bucketOK m42M m42bm15 m42K15 m42O15.values = true := by decide

end JSP000780.Finite
