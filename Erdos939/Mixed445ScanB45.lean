module
public import Erdos939.Mixed445C48
public import Erdos939.Mask50B45
public import Erdos939.Mixed445DEvRev1
public import Erdos939.Mixed445DEvRev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def mx445rB_45_13 : List (Nat × List Nat) := [(1247608746734077, []),(1396009989636349, []),(1439402483828125, []),(1738864998085357, [17789,158666]),(1763680453953613, []),(1810175696700301, []),(2145999551228125, [])]
theorem mx445B_45_13 : revDiffPairsOK d51evRev1 m50O45.values mx445C13 :=
  revDiffPairsOK_of_certs (by decide) m50bucket45 mx445rB_45_13 (by decide) (by decide)
def mx445rB_45_29 : List (Nat × List Nat) := [(1147496496078125, [643448,677887]),(1161764298828125, []),(1178592236328125, []),(1199205970148957, []),(1326840862578125, []),(1503656690178125, [98535]),(1630436461403549, []),(1774591412628125, [365033]),(1867022489400893, [470330]),(1941871315289213, [346774]),(2018549769371837, []),(2162550048828125, [672307])]
theorem mx445B_45_29 : revDiffPairsOK d51evRev2 m50O45.values mx445C29 :=
  revDiffPairsOK_of_certs (by decide) m50bucket45 mx445rB_45_29 (by decide) (by decide)
end JSP000780.Finite
