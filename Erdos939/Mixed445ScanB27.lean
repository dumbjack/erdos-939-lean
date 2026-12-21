module
public import Erdos939.Mixed445C48
public import Erdos939.Mask50B27
public import Erdos939.Mixed445DEvRev1
public import Erdos939.Mixed445DEvRev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def mx445rB_27_11 : List (Nat × List Nat) := [(1264187854692971, [700868]),(1269170045721323, [85621]),(1382999735730107, [47672]),(1650088085651243, [312925]),(1723353366696875, [620270]),(1736003407950779, [584457,647685]),(1970390966796875, [537643]),(2127642092422043, []),(2229153145008251, [471639,496010])]
theorem mx445B_27_11 : revDiffPairsOK d51evRev2 m50O27.values mx445C11 :=
  revDiffPairsOK_of_certs (by decide) m50bucket27 mx445rB_27_11 (by decide) (by decide)
def mx445rB_27_43 : List (Nat × List Nat) := [(1282370681030251, []),(1472841430304779, [167587,356793]),(1583197251446875, []),(1595520058974331, [21823,383461]),(1603202797905499, [292579]),(1796436768219067, [132031,178681]),(1797869016296875, []),(1864338796796875, [563408]),(1985258615890507, [85141,165370])]
theorem mx445B_27_43 : revDiffPairsOK d51evRev1 m50O27.values mx445C43 :=
  revDiffPairsOK_of_certs (by decide) m50bucket27 mx445rB_27_43 (by decide) (by decide)
end JSP000780.Finite
