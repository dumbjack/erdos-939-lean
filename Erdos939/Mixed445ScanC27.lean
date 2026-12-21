module
public import Erdos939.Mixed445C48
public import Erdos939.Mixed445DB27
public import Erdos939.Mixed445MEvRev1
public import Erdos939.Mixed445MEvRev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def mx445rC_27_11 : List (Nat × List Nat) := [(1264187854692971, []),(1269170045721323, [161897]),(1382999735730107, [115353,225724,454025,745935]),(1650088085651243, [80569]),(1723353366696875, [161897,237483]),(1736003407950779, []),(1970390966796875, [54663]),(2127642092422043, []),(2229153145008251, [])]
theorem mx445C_27_11 : revDiffPairsOK m50evRev2 d51O27.values mx445C11 :=
  revDiffPairsOK_of_certs (by decide) d51bucket27 mx445rC_27_11 (by decide) (by decide)
def mx445rC_27_43 : List (Nat × List Nat) := [(1282370681030251, [499931]),(1472841430304779, []),(1583197251446875, [799483]),(1595520058974331, [690739]),(1603202797905499, [421964]),(1796436768219067, [14364,330098]),(1797869016296875, [320564,442209,447813,534597]),(1864338796796875, []),(1985258615890507, [626584])]
theorem mx445C_27_43 : revDiffPairsOK m50evRev1 d51O27.values mx445C43 :=
  revDiffPairsOK_of_certs (by decide) d51bucket27 mx445rC_27_43 (by decide) (by decide)
end JSP000780.Finite
