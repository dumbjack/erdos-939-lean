module
public import Erdos939.Mixed445C48
public import Erdos939.Mixed445DB15
public import Erdos939.Mixed445MEvRev1
public import Erdos939.Mixed445MEvRev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def mx445rC_15_31 : List (Nat × List Nat) := [(1201975155859375, [566810]),(1210814847429199, []),(1226605089859375, [522392]),(1480272585859375, [71943,722836]),(1513890787609375, []),(1517566463014207, [217803]),(1520334029114383, []),(1707263598913999, []),(1883559343459375, [495488]),(1898470992842767, [21260,361192]),(2112986024047087, [190416,309267])]
theorem mx445C_15_31 : revDiffPairsOK m50evRev1 d51O15.values mx445C31 :=
  revDiffPairsOK_of_certs (by decide) d51bucket15 mx445rC_15_31 (by decide) (by decide)
def mx445rC_15_47 : List (Nat × List Nat) := [(1222791080775407, []),(1306960006409375, [499233]),(1322128325698607, []),(1351317547875647, [252222]),(1632591617145743, []),(1707865228521023, [793717]),(2020117440730751, [696232,793717]),(2029562275109375, [552953])]
theorem mx445C_15_47 : revDiffPairsOK m50evRev2 d51O15.values mx445C47 :=
  revDiffPairsOK_of_certs (by decide) d51bucket15 mx445rC_15_47 (by decide) (by decide)
end JSP000780.Finite
