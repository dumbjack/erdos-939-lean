module
public import Erdos939.Mask50Ev0

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50evok0_4 : evenMaskOK 800119 65521 m50em0 m50em2_0 ((m50E0.values.drop 10000).take 2500) = true := by decide
end JSP000780.Finite
