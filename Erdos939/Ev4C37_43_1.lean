module
public import Erdos939.Ev4Ev2
public import Erdos939.Ev4B9

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def ev4cr_37_43_1 : List (Nat × List Nat) := [(249647044854932683,[]),(252496642048088011,[]),(259631703062576875,[]),(263245156519632619,[]),(271374402286940107,[]),(279693111614623819,[398705])]
theorem ev4ch_37_43_1 : allSumCerts 1600033 ev4cm2 ev4bm37 ev4cfast2 ev4K37 ev4cr_37_43_1 = true := by decide
end JSP000780.Finite
