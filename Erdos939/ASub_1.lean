module
public import Erdos939.A2_0_1_1
public import Erdos939.A2_0_2_0
public import Erdos939.A2_0_2_1
public import Erdos939.A2_1_1_1
public import Erdos939.A2_1_2_0
public import Erdos939.A2_1_2_1
public import Erdos939.AF_0_1_128
public import Erdos939.AF_0_1_192
public import Erdos939.AF_0_2_0
public import Erdos939.AF_0_2_112
public import Erdos939.AF_0_2_16
public import Erdos939.AF_0_2_32
public import Erdos939.AF_0_2_48
public import Erdos939.AF_0_2_64
public import Erdos939.AF_0_2_80
public import Erdos939.AF_0_2_96
public import Erdos939.AF_1_1_128
public import Erdos939.AF_1_1_192
public import Erdos939.AF_1_2_0
public import Erdos939.AF_1_2_112
public import Erdos939.AF_1_2_16
public import Erdos939.AF_1_2_32
public import Erdos939.AF_1_2_48
public import Erdos939.AF_1_2_64
public import Erdos939.AF_1_2_80
public import Erdos939.AF_1_2_96
public import Erdos939.AR_0_1_128
public import Erdos939.AR_0_1_192
public import Erdos939.AR_0_2_0
public import Erdos939.AR_0_2_112
public import Erdos939.AR_0_2_16
public import Erdos939.AR_0_2_32
public import Erdos939.AR_0_2_48
public import Erdos939.AR_0_2_64
public import Erdos939.AR_0_2_80
public import Erdos939.AR_0_2_96
public import Erdos939.AR_1_1_128
public import Erdos939.AR_1_1_192
public import Erdos939.AR_1_2_0
public import Erdos939.AR_1_2_112
public import Erdos939.AR_1_2_16
public import Erdos939.AR_1_2_32
public import Erdos939.AR_1_2_48
public import Erdos939.AR_1_2_64
public import Erdos939.AR_1_2_80
public import Erdos939.AR_1_2_96

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hAFSub_1_1_128 : (aEm_0_1_128 &&& aEm_1_1_128) = aEm_0_1_128 := by decide
theorem hARSub_1_1_128 : (aEmR_0_1_128 &&& aEmR_1_1_128) = aEmR_0_1_128 := by decide
theorem hA2Sub_1_1_192 : (aEm2_0_1_192 &&& aEm2_1_1_192) = aEm2_0_1_192 := by decide
theorem hAFSub_1_1_192 : (aEm_0_1_192 &&& aEm_1_1_192) = aEm_0_1_192 := by decide
theorem hARSub_1_1_192 : (aEmR_0_1_192 &&& aEmR_1_1_192) = aEmR_0_1_192 := by decide
theorem hA2Sub_1_2_0 : (aEm2_0_2_0 &&& aEm2_1_2_0) = aEm2_0_2_0 := by decide
theorem hAFSub_1_2_0 : (aEm_0_2_0 &&& aEm_1_2_0) = aEm_0_2_0 := by decide
theorem hARSub_1_2_0 : (aEmR_0_2_0 &&& aEmR_1_2_0) = aEmR_0_2_0 := by decide
theorem hA2Sub_1_2_16 : (aEm2_0_2_16 &&& aEm2_1_2_16) = aEm2_0_2_16 := by decide
theorem hAFSub_1_2_16 : (aEm_0_2_16 &&& aEm_1_2_16) = aEm_0_2_16 := by decide
theorem hARSub_1_2_16 : (aEmR_0_2_16 &&& aEmR_1_2_16) = aEmR_0_2_16 := by decide
theorem hA2Sub_1_2_32 : (aEm2_0_2_32 &&& aEm2_1_2_32) = aEm2_0_2_32 := by decide
theorem hAFSub_1_2_32 : (aEm_0_2_32 &&& aEm_1_2_32) = aEm_0_2_32 := by decide
theorem hARSub_1_2_32 : (aEmR_0_2_32 &&& aEmR_1_2_32) = aEmR_0_2_32 := by decide
theorem hA2Sub_1_2_48 : (aEm2_0_2_48 &&& aEm2_1_2_48) = aEm2_0_2_48 := by decide
theorem hAFSub_1_2_48 : (aEm_0_2_48 &&& aEm_1_2_48) = aEm_0_2_48 := by decide
theorem hARSub_1_2_48 : (aEmR_0_2_48 &&& aEmR_1_2_48) = aEmR_0_2_48 := by decide
theorem hA2Sub_1_2_64 : (aEm2_0_2_64 &&& aEm2_1_2_64) = aEm2_0_2_64 := by decide
theorem hAFSub_1_2_64 : (aEm_0_2_64 &&& aEm_1_2_64) = aEm_0_2_64 := by decide
theorem hARSub_1_2_64 : (aEmR_0_2_64 &&& aEmR_1_2_64) = aEmR_0_2_64 := by decide
theorem hA2Sub_1_2_80 : (aEm2_0_2_80 &&& aEm2_1_2_80) = aEm2_0_2_80 := by decide
theorem hAFSub_1_2_80 : (aEm_0_2_80 &&& aEm_1_2_80) = aEm_0_2_80 := by decide
theorem hARSub_1_2_80 : (aEmR_0_2_80 &&& aEmR_1_2_80) = aEmR_0_2_80 := by decide
theorem hA2Sub_1_2_96 : (aEm2_0_2_96 &&& aEm2_1_2_96) = aEm2_0_2_96 := by decide
theorem hAFSub_1_2_96 : (aEm_0_2_96 &&& aEm_1_2_96) = aEm_0_2_96 := by decide
theorem hARSub_1_2_96 : (aEmR_0_2_96 &&& aEmR_1_2_96) = aEmR_0_2_96 := by decide
theorem hA2Sub_1_2_112 : (aEm2_0_2_112 &&& aEm2_1_2_112) = aEm2_0_2_112 := by decide
theorem hAFSub_1_2_112 : (aEm_0_2_112 &&& aEm_1_2_112) = aEm_0_2_112 := by decide
theorem hARSub_1_2_112 : (aEmR_0_2_112 &&& aEmR_1_2_112) = aEmR_0_2_112 := by decide
theorem hA2Sub_1_2_128 : (aEm2_0_2_128 &&& aEm2_1_2_128) = aEm2_0_2_128 := by decide
end JSP000780.Finite
