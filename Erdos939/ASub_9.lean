module
public import Erdos939.A2_1_2_2
public import Erdos939.A2_1_3_2
public import Erdos939.AF_1_2_208
public import Erdos939.AF_1_2_224
public import Erdos939.AF_1_3_208
public import Erdos939.AF_1_3_224
public import Erdos939.AR_1_1_192
public import Erdos939.AR_1_2_192
public import Erdos939.AR_1_2_208
public import Erdos939.AR_1_2_224
public import Erdos939.AR_1_3_192
public import Erdos939.AR_1_3_208
public import Erdos939.AR_1_3_224

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hARUni_1_1_192 : (aEmR_1_1_192 &&& aEmR_1_3_192) = aEmR_1_1_192 := by decide
theorem hARUni_1_2_192 : (aEmR_1_2_192 &&& aEmR_1_3_192) = aEmR_1_2_192 := by decide
theorem hA2Uni_1_2_208 : (aEm2_1_2_208 &&& aEm2_1_3_208) = aEm2_1_2_208 := by decide
theorem hAFUni_1_2_208 : (aEm_1_2_208 &&& aEm_1_3_208) = aEm_1_2_208 := by decide
theorem hARUni_1_2_208 : (aEmR_1_2_208 &&& aEmR_1_3_208) = aEmR_1_2_208 := by decide
theorem hA2Uni_1_2_224 : (aEm2_1_2_224 &&& aEm2_1_3_224) = aEm2_1_2_224 := by decide
theorem hAFUni_1_2_224 : (aEm_1_2_224 &&& aEm_1_3_224) = aEm_1_2_224 := by decide
theorem hARUni_1_2_224 : (aEmR_1_2_224 &&& aEmR_1_3_224) = aEmR_1_2_224 := by decide
end JSP000780.Finite
