module
public import Erdos939.Ev5Ev1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev5evok1_0 : evenMaskOK 800119 65521 ev5cm1 ev5cm2_1 ((ev5C1.values.drop 0).take 2500) = true := by decide
end JSP000780.Finite
