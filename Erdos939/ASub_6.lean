module
public import Erdos939.A2_0_1_1
public import Erdos939.A2_0_2_2
public import Erdos939.A2_0_3_2
public import Erdos939.A2_1_0_0
public import Erdos939.A2_1_1_0
public import Erdos939.A2_1_2_0
public import Erdos939.A2_1_3_0
public import Erdos939.AF_0_0_160
public import Erdos939.AF_0_1_192
public import Erdos939.AF_0_2_160
public import Erdos939.AF_0_2_176
public import Erdos939.AF_0_2_192
public import Erdos939.AF_0_2_208
public import Erdos939.AF_0_2_224
public import Erdos939.AF_0_3_160
public import Erdos939.AF_0_3_176
public import Erdos939.AF_0_3_192
public import Erdos939.AF_0_3_208
public import Erdos939.AF_0_3_224
public import Erdos939.AF_1_0_16
public import Erdos939.AF_1_2_16
public import Erdos939.AF_1_3_16
public import Erdos939.AR_0_0_160
public import Erdos939.AR_0_1_192
public import Erdos939.AR_0_2_160
public import Erdos939.AR_0_2_176
public import Erdos939.AR_0_2_192
public import Erdos939.AR_0_2_208
public import Erdos939.AR_0_2_224
public import Erdos939.AR_0_3_160
public import Erdos939.AR_0_3_176
public import Erdos939.AR_0_3_192
public import Erdos939.AR_0_3_208
public import Erdos939.AR_0_3_224
public import Erdos939.AR_1_0_0
public import Erdos939.AR_1_1_0
public import Erdos939.AR_1_2_0
public import Erdos939.AR_1_3_0

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hA2Uni_0_2_160 : (aEm2_0_2_160 &&& aEm2_0_3_160) = aEm2_0_2_160 := by decide
theorem hAFUni_0_0_160 : (aEm_0_0_160 &&& aEm_0_3_160) = aEm_0_0_160 := by decide
theorem hAFUni_0_2_160 : (aEm_0_2_160 &&& aEm_0_3_160) = aEm_0_2_160 := by decide
theorem hARUni_0_0_160 : (aEmR_0_0_160 &&& aEmR_0_3_160) = aEmR_0_0_160 := by decide
theorem hARUni_0_2_160 : (aEmR_0_2_160 &&& aEmR_0_3_160) = aEmR_0_2_160 := by decide
theorem hA2Uni_0_2_176 : (aEm2_0_2_176 &&& aEm2_0_3_176) = aEm2_0_2_176 := by decide
theorem hAFUni_0_2_176 : (aEm_0_2_176 &&& aEm_0_3_176) = aEm_0_2_176 := by decide
theorem hARUni_0_2_176 : (aEmR_0_2_176 &&& aEmR_0_3_176) = aEmR_0_2_176 := by decide
theorem hA2Uni_0_1_192 : (aEm2_0_1_192 &&& aEm2_0_3_192) = aEm2_0_1_192 := by decide
theorem hA2Uni_0_2_192 : (aEm2_0_2_192 &&& aEm2_0_3_192) = aEm2_0_2_192 := by decide
theorem hAFUni_0_1_192 : (aEm_0_1_192 &&& aEm_0_3_192) = aEm_0_1_192 := by decide
theorem hAFUni_0_2_192 : (aEm_0_2_192 &&& aEm_0_3_192) = aEm_0_2_192 := by decide
theorem hARUni_0_1_192 : (aEmR_0_1_192 &&& aEmR_0_3_192) = aEmR_0_1_192 := by decide
theorem hARUni_0_2_192 : (aEmR_0_2_192 &&& aEmR_0_3_192) = aEmR_0_2_192 := by decide
theorem hA2Uni_0_2_208 : (aEm2_0_2_208 &&& aEm2_0_3_208) = aEm2_0_2_208 := by decide
theorem hAFUni_0_2_208 : (aEm_0_2_208 &&& aEm_0_3_208) = aEm_0_2_208 := by decide
theorem hARUni_0_2_208 : (aEmR_0_2_208 &&& aEmR_0_3_208) = aEmR_0_2_208 := by decide
theorem hA2Uni_0_2_224 : (aEm2_0_2_224 &&& aEm2_0_3_224) = aEm2_0_2_224 := by decide
theorem hAFUni_0_2_224 : (aEm_0_2_224 &&& aEm_0_3_224) = aEm_0_2_224 := by decide
theorem hARUni_0_2_224 : (aEmR_0_2_224 &&& aEmR_0_3_224) = aEmR_0_2_224 := by decide
theorem hA2Uni_1_0_0 : (aEm2_1_0_0 &&& aEm2_1_3_0) = aEm2_1_0_0 := by decide
theorem hA2Uni_1_1_0 : (aEm2_1_1_0 &&& aEm2_1_3_0) = aEm2_1_1_0 := by decide
theorem hA2Uni_1_2_0 : (aEm2_1_2_0 &&& aEm2_1_3_0) = aEm2_1_2_0 := by decide
theorem hARUni_1_0_0 : (aEmR_1_0_0 &&& aEmR_1_3_0) = aEmR_1_0_0 := by decide
theorem hARUni_1_1_0 : (aEmR_1_1_0 &&& aEmR_1_3_0) = aEmR_1_1_0 := by decide
theorem hARUni_1_2_0 : (aEmR_1_2_0 &&& aEmR_1_3_0) = aEmR_1_2_0 := by decide
theorem hA2Uni_1_0_16 : (aEm2_1_0_16 &&& aEm2_1_3_16) = aEm2_1_0_16 := by decide
theorem hA2Uni_1_2_16 : (aEm2_1_2_16 &&& aEm2_1_3_16) = aEm2_1_2_16 := by decide
theorem hAFUni_1_0_16 : (aEm_1_0_16 &&& aEm_1_3_16) = aEm_1_0_16 := by decide
theorem hAFUni_1_2_16 : (aEm_1_2_16 &&& aEm_1_3_16) = aEm_1_2_16 := by decide
end JSP000780.Finite
