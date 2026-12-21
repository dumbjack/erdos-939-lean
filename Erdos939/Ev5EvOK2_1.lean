module
public import Erdos939.Ev5Ev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev5evok2_1 : evenMaskOK 800119 65521 ev5cm2 ev5cm2_2 ((ev5C2.values.drop 2500).take 2500) = true := by decide
end JSP000780.Finite
