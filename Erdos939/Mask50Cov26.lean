module
public import Erdos939.Mask50Trees

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50c26 : (List.range' 1446 256).all (fun x => (fastAt 1125899906842624 1023 322 141 x).all (covered48 m50E m50O)) = true := by decide
end JSP000780.Finite
