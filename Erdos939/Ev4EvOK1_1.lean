module
public import Erdos939.Ev4Ev1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev4evok1_1 : evenMaskOK 1600033 65521 ev4cm1 ev4cm2_1 ((ev4C1.values.drop 2500).take 2500) = true := by decide
end JSP000780.Finite
