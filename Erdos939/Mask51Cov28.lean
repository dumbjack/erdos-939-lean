module
public import Erdos939.Mask51Data

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

theorem m51c28 : (List.range' 305 128).all (fun x => (fastAt5 2251799813685248 362 156 82 50 x).all (covered5 m51ev m51O)) = true := by decide

end JSP000780.Finite
