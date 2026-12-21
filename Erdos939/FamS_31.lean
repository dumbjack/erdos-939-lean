module
public import Erdos939.CSqBand
public import Erdos939.CSqRoots

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hFam_59_0 : oddFamilySqSliceOK cSqBand cSqRoots 3 1 1115 4853 0 1500 = true := by decide
end JSP000780.Finite
