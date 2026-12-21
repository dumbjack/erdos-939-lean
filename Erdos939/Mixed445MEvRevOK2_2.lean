module
public import Erdos939.Mixed445MEvRev2

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50evrevok2_2 : evenMaskRevOK 800119 m50emRev2 ((m50E2.values.drop 5000).take 2500) = true := by decide
end JSP000780.Finite
