module
public import Erdos939.Ev4Ev2
public import Erdos939.Ev4B21

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def ev4cr_85_91_1 : List (Nat × List Nat) := [(223034656114046875,[]),(223341515664073339,[]),(230544403190574043,[]),(232535942642200699,[489589]),(236562870537477403,[]),(250793089267291099,[]),(253201009589661019,[353389,1333851]),(253221897382132987,[72069]),(257021011458116443,[]),(279962166748046875,[]),(280496484362272123,[]),(282390327430699579,[13429])]
theorem ev4ch_85_91_1 : allSumCerts 1600033 ev4cm2 ev4bm85 ev4cfast2 ev4K85 ev4cr_85_91_1 = true := by decide
end JSP000780.Finite
