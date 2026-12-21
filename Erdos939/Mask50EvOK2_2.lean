module
public import Erdos939.Mask50Ev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50evok2_2 : evenMaskOK 800119 65521 m50em2 m50em2_2 ((m50E2.values.drop 5000).take 2500) = true := by decide
end JSP000780.Finite
