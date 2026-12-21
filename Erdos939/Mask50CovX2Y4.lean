module
public import Erdos939.Mask50Trees

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50cX2Y4 : (List.range' 783 241).all (fun y => (fastXY 1125899906842624 322 141 2 y).all (covered48 m50E m50O)) = true := by decide
end JSP000780.Finite
