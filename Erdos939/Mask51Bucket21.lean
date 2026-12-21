module
public import Erdos939.Mask51Data

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

theorem m51bucket21 : bucketOK m51M m51bm21 m51K21 m51O21.values = true := by decide

end JSP000780.Finite
