module
public import Erdos939.Ev6Trees

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev6covX1Y2 : allOddPow 9007199254740992 (1 ^ 4) 5 (allOddZW 9007199254740992 228 95 (oddCovered 384 64 17592186044416 140737488355328 ev6O ev6C)) 256 937 = true := by decide
end JSP000780.Finite
