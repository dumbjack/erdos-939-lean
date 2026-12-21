module
public import Erdos939.AF_0_1_0
public import Erdos939.AO_0_1_0
public import Erdos939.BmC_0_0_1

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def rM_0_0_1_1_0 : List (Nat × List Nat) := [(812990017201,[1321057,1538185]),(194839193667601,[1944991]),(1951989031299601,[332955,1576098,1600300]),(2498705294406001,[438609,616617]),(26159944863753601,[1149444,1712110])]
theorem hM_0_0_1_1_0 : allDiffCertsList 2000003 aEm_0_1_0 bmC_0_0_1 aFast_0_1_0 kC_0_0_1 rM_0_0_1_1_0 = true := by decide
end JSP000780.Finite
