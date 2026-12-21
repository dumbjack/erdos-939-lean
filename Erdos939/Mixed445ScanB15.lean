module
public import Erdos939.Mixed445C48
public import Erdos939.Mask50B15
public import Erdos939.Mixed445DEvRev1
public import Erdos939.Mixed445DEvRev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def mx445rB_15_31 : List (Nat × List Nat) := [(1201975155859375, []),(1210814847429199, [170957]),(1226605089859375, []),(1480272585859375, [507016,748296]),(1513890787609375, []),(1517566463014207, [590979,686400]),(1520334029114383, [535552,560332]),(1707263598913999, [22073,439346,728350]),(1883559343459375, []),(1898470992842767, []),(2112986024047087, [])]
theorem mx445B_15_31 : revDiffPairsOK d51evRev1 m50O15.values mx445C31 :=
  revDiffPairsOK_of_certs (by decide) m50bucket15 mx445rB_15_31 (by decide) (by decide)
def mx445rB_15_47 : List (Nat × List Nat) := [(1222791080775407, [620245,795362]),(1306960006409375, [225151,572778,779608]),(1322128325698607, [547412,583631]),(1351317547875647, [269008,610615]),(1632591617145743, []),(1707865228521023, [458777]),(2020117440730751, []),(2029562275109375, [177551,407958])]
theorem mx445B_15_47 : revDiffPairsOK d51evRev2 m50O15.values mx445C47 :=
  revDiffPairsOK_of_certs (by decide) m50bucket15 mx445rB_15_47 (by decide) (by decide)
end JSP000780.Finite
