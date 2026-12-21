module
public import Erdos939.Mixed445MEvRev1

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50evrevok1_1 : evenMaskRevOK 800119 m50emRev1 ((m50E1.values.drop 2500).take 2500) = true := by decide
end JSP000780.Finite
