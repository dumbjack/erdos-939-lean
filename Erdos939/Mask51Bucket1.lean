module
public import Erdos939.Mask51Data

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

theorem m51bucket1 : bucketOK m51M m51bm1 m51K1 m51O1.values = true := by decide

end JSP000780.Finite
