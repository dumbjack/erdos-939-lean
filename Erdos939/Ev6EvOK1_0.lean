module
public import Erdos939.Ev6Ev1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev6evok1_0 : evenMaskOK 400009 65521 ev6cm1 ev6cm2_1 ((ev6C1.values.drop 0).take 2500) = true := by decide
end JSP000780.Finite
