module
public import Erdos939.Ev4Ev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev4evok2_0 : evenMaskOK 1600033 65521 ev4cm2 ev4cm2_2 ((ev4C2.values.drop 0).take 2500) = true := by decide
end JSP000780.Finite
