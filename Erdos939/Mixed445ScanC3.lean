module
public import Erdos939.Mixed445C48
public import Erdos939.Mixed445DB3
public import Erdos939.Mixed445MEvRev1
public import Erdos939.Mixed445MEvRev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def mx445rC_3_19 : List (Nat × List Nat) := [(1142489501553907, [255605,337019,419107]),(1435629326171875, [360543,722705]),(1583548311814579, [265339,429048,499039,532937,608548]),(1786071256261843, [224194,427770]),(2019830022537379, [153135,219271,297558]),(2197546977020419, []),(2201833501574851, [])]
theorem mx445C_3_19 : revDiffPairsOK m50evRev1 d51O3.values mx445C19 :=
  revDiffPairsOK_of_certs (by decide) d51bucket3 mx445rC_3_19 (by decide) (by decide)
def mx445rC_3_35 : List (Nat × List Nat) := [(1234302311013443, [294019,406328,430848,515080]),(1266532006060739, []),(1267750381821875, [2340]),(1397907763671875, [134112,483388]),(1538687751171875, []),(1545694825126451, [207160,752411]),(1916984584049699, [14143,55433,129895,704230]),(2149422977421875, [515080])]
theorem mx445C_3_35 : revDiffPairsOK m50evRev2 d51O3.values mx445C35 :=
  revDiffPairsOK_of_certs (by decide) d51bucket3 mx445rC_3_35 (by decide) (by decide)
end JSP000780.Finite
