module
public import Erdos939.Mixed445C48
public import Erdos939.Mask50B21
public import Erdos939.Mixed445DEvRev1
public import Erdos939.Mixed445DEvRev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def mx445rB_21_5 : List (Nat × List Nat) := [(1236502813842149, []),(1344549883801301, [199259,458858,461250]),(1553066534253125, []),(1563270040503125, []),(1593224064453125, [338684,732817]),(1677481467044549, []),(1731590713203125, []),(1733405626953125, [455643]),(2026361296953125, [505672,739245]),(2029430697877541, []),(2072381620203125, []),(2073322184997557, []),(2119447102653125, [])]
theorem mx445B_21_5 : revDiffPairsOK d51evRev2 m50O21.values mx445C5 :=
  revDiffPairsOK_of_certs (by decide) m50bucket21 mx445rB_21_5 (by decide) (by decide)
def mx445rB_21_37 : List (Nat × List Nat) := [(1246181937653125, []),(1483310580203125, []),(1490453008703125, []),(1496253867595861, [732792]),(1514596658735173, []),(1559914552888693, []),(1673794546820533, [56279,554065]),(1733223876953125, [232375,525338,732792,781261]),(1933874211641701, [])]
theorem mx445B_21_37 : revDiffPairsOK d51evRev1 m50O21.values mx445C37 :=
  revDiffPairsOK_of_certs (by decide) m50bucket21 mx445rB_21_37 (by decide) (by decide)
end JSP000780.Finite
