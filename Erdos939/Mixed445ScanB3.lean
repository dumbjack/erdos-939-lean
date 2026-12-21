module
public import Erdos939.Mixed445C48
public import Erdos939.Mask50B3
public import Erdos939.Mixed445DEvRev1
public import Erdos939.Mixed445DEvRev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def mx445rB_3_19 : List (Nat × List Nat) := [(1142489501553907, [278176]),(1435629326171875, [589811]),(1583548311814579, [573224]),(1786071256261843, [562557]),(2019830022537379, [154466,619899]),(2197546977020419, []),(2201833501574851, [])]
theorem mx445B_3_19 : revDiffPairsOK d51evRev1 m50O3.values mx445C19 :=
  revDiffPairsOK_of_certs (by decide) m50bucket3 mx445rB_3_19 (by decide) (by decide)
def mx445rB_3_35 : List (Nat × List Nat) := [(1234302311013443, []),(1266532006060739, [303596,416958,520160,622887]),(1267750381821875, [171461,609234,755242]),(1397907763671875, []),(1538687751171875, []),(1545694825126451, [311083,499417]),(1916984584049699, [691768]),(2149422977421875, [])]
theorem mx445B_3_35 : revDiffPairsOK d51evRev2 m50O3.values mx445C35 :=
  revDiffPairsOK_of_certs (by decide) m50bucket3 mx445rB_3_35 (by decide) (by decide)
end JSP000780.Finite
