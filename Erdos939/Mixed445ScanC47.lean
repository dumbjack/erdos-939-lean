module
public import Erdos939.Mixed445C48
public import Erdos939.Mixed445DB47
public import Erdos939.Mixed445MEvRev0
public import Erdos939.Mixed445MEvRev1
public import Erdos939.Mixed445MEvRev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def mx445rC_47_15 : List (Nat × List Nat) := [(1152949144675887, [360017]),(1232391075563871, []),(1313040290206527, [128282]),(1409117972634351, []),(1445515106067567, []),(1484686783209375, []),(1628216203359375, []),(1628686918659375, []),(1635273929740959, [153072]),(1667772751700511, []),(1754488123141599, []),(1793898967197519, []),(1813780566902367, []),(1832849237109375, []),(1878555250428831, []),(1946195068359375, []),(1982454068893599, [2350]),(2036351555409375, []),(2120945326439679, []),(2144234479359375, []),(2164483503590607, []),(2199457565859375, [])]
theorem mx445C_47_15 : revDiffPairsOK m50evRev1 d51O47.values mx445C15 :=
  revDiffPairsOK_of_certs (by decide) d51bucket47 mx445rC_47_15 (by decide) (by decide)
def mx445rC_47_31 : List (Nat × List Nat) := [(1201975155859375, []),(1210814847429199, []),(1226605089859375, []),(1480272585859375, []),(1513890787609375, []),(1517566463014207, []),(1520334029114383, []),(1707263598913999, [128282]),(1883559343459375, []),(1898470992842767, []),(2112986024047087, [2350])]
theorem mx445C_47_31 : revDiffPairsOK m50evRev2 d51O47.values mx445C31 :=
  revDiffPairsOK_of_certs (by decide) d51bucket47 mx445rC_47_31 (by decide) (by decide)
def mx445rC_47_47 : List (Nat × List Nat) := [(1222791080775407, []),(1306960006409375, []),(1322128325698607, [221543,703681]),(1351317547875647, [222686]),(1632591617145743, [222686]),(1707865228521023, []),(2020117440730751, []),(2029562275109375, [222686])]
theorem mx445C_47_47 : revDiffPairsOK m50evRev0 d51O47.values mx445C47 :=
  revDiffPairsOK_of_certs (by decide) d51bucket47 mx445rC_47_47 (by decide) (by decide)
end JSP000780.Finite
