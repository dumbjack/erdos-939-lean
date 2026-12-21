module
public import Erdos939.Mask51Data

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

theorem m51bucket29 : bucketOK m51M m51bm29 m51K29 m51O29.values = true := by decide

end JSP000780.Finite
