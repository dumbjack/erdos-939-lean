module
public import Erdos939.Mixed445C48
public import Erdos939.Mask50B47
public import Erdos939.Mixed445DEvRev0
public import Erdos939.Mixed445DEvRev1
public import Erdos939.Mixed445DEvRev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def mx445rB_47_15 : List (Nat × List Nat) := [(1152949144675887, []),(1232391075563871, []),(1313040290206527, [43043]),(1409117972634351, []),(1445515106067567, []),(1484686783209375, []),(1628216203359375, []),(1628686918659375, []),(1635273929740959, []),(1667772751700511, []),(1754488123141599, []),(1793898967197519, []),(1813780566902367, []),(1832849237109375, []),(1878555250428831, [43043]),(1946195068359375, []),(1982454068893599, []),(2036351555409375, []),(2120945326439679, []),(2144234479359375, []),(2164483503590607, []),(2199457565859375, [])]
theorem mx445B_47_15 : revDiffPairsOK d51evRev1 m50O47.values mx445C15 :=
  revDiffPairsOK_of_certs (by decide) m50bucket47 mx445rB_47_15 (by decide) (by decide)
def mx445rB_47_31 : List (Nat × List Nat) := [(1201975155859375, []),(1210814847429199, []),(1226605089859375, []),(1480272585859375, []),(1513890787609375, []),(1517566463014207, []),(1520334029114383, []),(1707263598913999, []),(1883559343459375, []),(1898470992842767, [485804]),(2112986024047087, [])]
theorem mx445B_47_31 : revDiffPairsOK d51evRev2 m50O47.values mx445C31 :=
  revDiffPairsOK_of_certs (by decide) m50bucket47 mx445rB_47_31 (by decide) (by decide)
def mx445rB_47_47 : List (Nat × List Nat) := [(1222791080775407, [784530]),(1306960006409375, [43043]),(1322128325698607, []),(1351317547875647, []),(1632591617145743, []),(1707865228521023, []),(2020117440730751, [170743]),(2029562275109375, [])]
theorem mx445B_47_47 : revDiffPairsOK d51evRev0 m50O47.values mx445C47 :=
  revDiffPairsOK_of_certs (by decide) m50bucket47 mx445rB_47_47 (by decide) (by decide)
end JSP000780.Finite
