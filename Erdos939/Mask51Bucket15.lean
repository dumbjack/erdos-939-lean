module
public import Erdos939.Mask51Data

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

theorem m51bucket15 : bucketOK m51M m51bm15 m51K15 m51O15.values = true := by decide

end JSP000780.Finite
