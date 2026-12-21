module
public import Erdos939.AO_1_2_4
public import Erdos939.AR_1_2_176
public import Erdos939.BmB_1_0_129

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_1_2_129_65_0 : List (Nat × List Nat) := [(42115018300060625,[569014,1952840]),(55678131299710625,[276122]),(60854149000360625,[960252,1557526]),(78561824583010625,[278720,592474,734136]),(92344305489160625,[500041,1387069,1693892,1923201]),(99878847652510625,[])]
theorem hM_1_2_129_65_0 : allRevDiffCertsList 2000003 aEmR_1_2_176 bmB_1_0_129 aFast_1_2_176 kB_1_0_129 rM_1_2_129_65_0 = true := by decide
end JSP000780.Finite
