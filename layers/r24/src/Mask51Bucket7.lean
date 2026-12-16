import Mask51Data

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

theorem m51bucket7 : bucketOK m51M m51bm7 m51K7 m51O7.values = true := by decide

end JSP000780.Finite
