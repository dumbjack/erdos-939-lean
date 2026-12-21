module
public import Erdos939.Mask42Data

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

theorem m42bucket11 : bucketOK m42M m42bm11 m42K11 m42O11.values = true := by decide

end JSP000780.Finite
