module
public import Erdos939.ADefs
public import Erdos939.AF_0_3_112
public import Erdos939.AF_0_3_128
public import Erdos939.AF_0_3_144
public import Erdos939.AF_0_3_16
public import Erdos939.AF_0_3_160
public import Erdos939.AF_0_3_176
public import Erdos939.AF_0_3_192
public import Erdos939.AF_0_3_208
public import Erdos939.AF_0_3_224
public import Erdos939.AF_0_3_32
public import Erdos939.AF_0_3_48
public import Erdos939.AF_0_3_64
public import Erdos939.AF_0_3_80
public import Erdos939.AF_0_3_96
public import Erdos939.AO_0_3_0
public import Erdos939.AO_0_3_1
public import Erdos939.AO_0_3_2
public import Erdos939.AO_0_3_3
public import Erdos939.AO_0_3_4
public import Erdos939.AOk_0_0
public import Erdos939.AOk_0_1
public import Erdos939.AOk_0_2
public import Erdos939.AOrbEq
public import Erdos939.AR_0_3_0
public import Erdos939.AR_0_3_112
public import Erdos939.AR_0_3_128
public import Erdos939.AR_0_3_144
public import Erdos939.AR_0_3_16
public import Erdos939.AR_0_3_160
public import Erdos939.AR_0_3_176
public import Erdos939.AR_0_3_192
public import Erdos939.AR_0_3_208
public import Erdos939.AR_0_3_224
public import Erdos939.AR_0_3_32
public import Erdos939.AR_0_3_48
public import Erdos939.AR_0_3_64
public import Erdos939.AR_0_3_80
public import Erdos939.AR_0_3_96
public import Erdos939.ASub_0
public import Erdos939.ASub_1
public import Erdos939.ASub_2
public import Erdos939.ASub_3
public import Erdos939.ASub_4
public import Erdos939.ASub_5
public import Erdos939.ASub_6
public import Erdos939.ASub_7
public import Erdos939.ASub_8
public import Erdos939.ASub_9

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hAFast_0_3_0 {a : Nat} (h : IsABand 0 3 0 a) : aFast_0_3_0 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hb := hABit_0_0_0 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 0 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_0_0 hb.1) (Or.inl ((oSqOrbEq_0 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hb := hABit_0_1_0 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 0 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_1_0 hb.1) (Or.inl ((oSqOrbEq_0 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hb := hABit_0_2_0 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 0 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_0 hb.1) (Or.inr ((oNsOrbEq_0 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hARev_0_3_0 {a : Nat} (h : IsABand 0 3 0 a) : maskedEvenRev 2000003 aEmR_0_3_0 aFast_0_3_0 a = true := by
  have hf := hAFast_0_3_0 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hb := hABit_0_0_0 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_0_0 hb.2, hf, Bool.and_self]
  · have hb := hABit_0_1_0 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_1_0 hb.2.2, hf, Bool.and_self]
  · have hb := hABit_0_2_0 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_0 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_16 {a : Nat} (h : IsABand 0 3 16 a) : aFast_0_3_16 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hb := hABit_0_0_16 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_0_16 hb.1) (Or.inl ((oSqOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_16 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_16 hb.1) (Or.inr ((oNsOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_16 {a : Nat} (h : IsABand 0 3 16 a) : maskedEven 2000003 aEm_0_3_16 aFast_0_3_16 a = true := by
  have hf := hAFast_0_3_16 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hb := hABit_0_0_16 hv4 hv64 hpar hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_0_16 hb.2.1), hf, Bool.and_self]
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_16 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_16 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_16 {a : Nat} (h : IsABand 0 3 16 a) : maskedEvenRev 2000003 aEmR_0_3_16 aFast_0_3_16 a = true := by
  have hf := hAFast_0_3_16 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hb := hABit_0_0_16 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_0_16 hb.2.2, hf, Bool.and_self]
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_16 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_16 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_32 {a : Nat} (h : IsABand 0 3 32 a) : aFast_0_3_32 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_32 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_1_32 hb.1) (Or.inl ((oSqOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hb := hABit_0_2_32 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_32 hb.1) (Or.inr ((oNsOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_32 {a : Nat} (h : IsABand 0 3 32 a) : maskedEven 2000003 aEm_0_3_32 aFast_0_3_32 a = true := by
  have hf := hAFast_0_3_32 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_32 hv4 hv64 hpar hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_1_32 hb.2.1), hf, Bool.and_self]
  · have hb := hABit_0_2_32 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_32 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_32 {a : Nat} (h : IsABand 0 3 32 a) : maskedEvenRev 2000003 aEmR_0_3_32 aFast_0_3_32 a = true := by
  have hf := hAFast_0_3_32 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_32 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_1_32 hb.2.2, hf, Bool.and_self]
  · have hb := hABit_0_2_32 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_32 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_48 {a : Nat} (h : IsABand 0 3 48 a) : aFast_0_3_48 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_48 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_1_48 hb.1) (Or.inl ((oSqOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hb := hABit_0_2_48 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_48 hb.1) (Or.inr ((oNsOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_48 {a : Nat} (h : IsABand 0 3 48 a) : maskedEven 2000003 aEm_0_3_48 aFast_0_3_48 a = true := by
  have hf := hAFast_0_3_48 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_48 hv4 hv64 hpar hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_1_48 hb.2.1), hf, Bool.and_self]
  · have hb := hABit_0_2_48 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_48 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_48 {a : Nat} (h : IsABand 0 3 48 a) : maskedEvenRev 2000003 aEmR_0_3_48 aFast_0_3_48 a = true := by
  have hf := hAFast_0_3_48 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_48 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_1_48 hb.2.2, hf, Bool.and_self]
  · have hb := hABit_0_2_48 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_48 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_64 {a : Nat} (h : IsABand 0 3 64 a) : aFast_0_3_64 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hb := hABit_0_0_64 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_0_64 hb.1) (Or.inl ((oSqOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_64 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_64 hb.1) (Or.inr ((oNsOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_64 {a : Nat} (h : IsABand 0 3 64 a) : maskedEven 2000003 aEm_0_3_64 aFast_0_3_64 a = true := by
  have hf := hAFast_0_3_64 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hb := hABit_0_0_64 hv4 hv64 hpar hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_0_64 hb.2.1), hf, Bool.and_self]
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_64 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_64 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_64 {a : Nat} (h : IsABand 0 3 64 a) : maskedEvenRev 2000003 aEmR_0_3_64 aFast_0_3_64 a = true := by
  have hf := hAFast_0_3_64 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hb := hABit_0_0_64 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_0_64 hb.2.2, hf, Bool.and_self]
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_64 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_64 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_80 {a : Nat} (h : IsABand 0 3 80 a) : aFast_0_3_80 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_80 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 1 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_1_80 hb.1) (Or.inl ((oSqOrbEq_1 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hb := hABit_0_2_80 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 1 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_80 hb.1) (Or.inr ((oNsOrbEq_1 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_80 {a : Nat} (h : IsABand 0 3 80 a) : maskedEven 2000003 aEm_0_3_80 aFast_0_3_80 a = true := by
  have hf := hAFast_0_3_80 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_80 hv4 hv64 hpar hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_1_80 hb.2.1), hf, Bool.and_self]
  · have hb := hABit_0_2_80 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_80 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_80 {a : Nat} (h : IsABand 0 3 80 a) : maskedEvenRev 2000003 aEmR_0_3_80 aFast_0_3_80 a = true := by
  have hf := hAFast_0_3_80 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_80 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_1_80 hb.2.2, hf, Bool.and_self]
  · have hb := hABit_0_2_80 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_80 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_96 {a : Nat} (h : IsABand 0 3 96 a) : aFast_0_3_96 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hb := hABit_0_0_96 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_0_96 hb.1) (Or.inl ((oSqOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_96 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_96 hb.1) (Or.inr ((oNsOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_96 {a : Nat} (h : IsABand 0 3 96 a) : maskedEven 2000003 aEm_0_3_96 aFast_0_3_96 a = true := by
  have hf := hAFast_0_3_96 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hb := hABit_0_0_96 hv4 hv64 hpar hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_0_96 hb.2.1), hf, Bool.and_self]
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_96 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_96 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_96 {a : Nat} (h : IsABand 0 3 96 a) : maskedEvenRev 2000003 aEmR_0_3_96 aFast_0_3_96 a = true := by
  have hf := hAFast_0_3_96 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hb := hABit_0_0_96 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_0_96 hb.2.2, hf, Bool.and_self]
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_96 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_96 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_112 {a : Nat} (h : IsABand 0 3 112 a) : aFast_0_3_112 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_112 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 4 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_112 hb.1) (Or.inr ((oNsOrbEq_4 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_112 {a : Nat} (h : IsABand 0 3 112 a) : maskedEven 2000003 aEm_0_3_112 aFast_0_3_112 a = true := by
  have hf := hAFast_0_3_112 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_112 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_112 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_112 {a : Nat} (h : IsABand 0 3 112 a) : maskedEvenRev 2000003 aEmR_0_3_112 aFast_0_3_112 a = true := by
  have hf := hAFast_0_3_112 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_112 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_112 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_128 {a : Nat} (h : IsABand 0 3 128 a) : aFast_0_3_128 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_128 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_1_128 hb.1) (Or.inl ((oSqOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hb := hABit_0_2_128 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_128 hb.1) (Or.inr ((oNsOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_128 {a : Nat} (h : IsABand 0 3 128 a) : maskedEven 2000003 aEm_0_3_128 aFast_0_3_128 a = true := by
  have hf := hAFast_0_3_128 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_128 hv4 hv64 hpar hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_1_128 hb.2.1), hf, Bool.and_self]
  · have hb := hABit_0_2_128 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_128 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_128 {a : Nat} (h : IsABand 0 3 128 a) : maskedEvenRev 2000003 aEmR_0_3_128 aFast_0_3_128 a = true := by
  have hf := hAFast_0_3_128 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_128 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_1_128 hb.2.2, hf, Bool.and_self]
  · have hb := hABit_0_2_128 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_128 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_144 {a : Nat} (h : IsABand 0 3 144 a) : aFast_0_3_144 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hb := hABit_0_0_144 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_0_144 hb.1) (Or.inl ((oSqOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_144 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_144 hb.1) (Or.inr ((oNsOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_144 {a : Nat} (h : IsABand 0 3 144 a) : maskedEven 2000003 aEm_0_3_144 aFast_0_3_144 a = true := by
  have hf := hAFast_0_3_144 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hb := hABit_0_0_144 hv4 hv64 hpar hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_0_144 hb.2.1), hf, Bool.and_self]
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_144 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_144 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_144 {a : Nat} (h : IsABand 0 3 144 a) : maskedEvenRev 2000003 aEmR_0_3_144 aFast_0_3_144 a = true := by
  have hf := hAFast_0_3_144 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hb := hABit_0_0_144 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_0_144 hb.2.2, hf, Bool.and_self]
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_144 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_144 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_160 {a : Nat} (h : IsABand 0 3 160 a) : aFast_0_3_160 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hb := hABit_0_0_160 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 1 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_0_160 hb.1) (Or.inl ((oSqOrbEq_1 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_160 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 1 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_160 hb.1) (Or.inr ((oNsOrbEq_1 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_160 {a : Nat} (h : IsABand 0 3 160 a) : maskedEven 2000003 aEm_0_3_160 aFast_0_3_160 a = true := by
  have hf := hAFast_0_3_160 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hb := hABit_0_0_160 hv4 hv64 hpar hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_0_160 hb.2.1), hf, Bool.and_self]
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_160 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_160 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_160 {a : Nat} (h : IsABand 0 3 160 a) : maskedEvenRev 2000003 aEmR_0_3_160 aFast_0_3_160 a = true := by
  have hf := hAFast_0_3_160 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hb := hABit_0_0_160 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_0_160 hb.2.2, hf, Bool.and_self]
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_160 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_160 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_176 {a : Nat} (h : IsABand 0 3 176 a) : aFast_0_3_176 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_176 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 4 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_176 hb.1) (Or.inr ((oNsOrbEq_4 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_176 {a : Nat} (h : IsABand 0 3 176 a) : maskedEven 2000003 aEm_0_3_176 aFast_0_3_176 a = true := by
  have hf := hAFast_0_3_176 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_176 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_176 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_176 {a : Nat} (h : IsABand 0 3 176 a) : maskedEvenRev 2000003 aEmR_0_3_176 aFast_0_3_176 a = true := by
  have hf := hAFast_0_3_176 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_176 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_176 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_192 {a : Nat} (h : IsABand 0 3 192 a) : aFast_0_3_192 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_192 hv4 hv64 hpar hra hlt hu
    have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_1_192 hb.1) (Or.inl ((oSqOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu))
  · have hb := hABit_0_2_192 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_192 hb.1) (Or.inr ((oNsOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_192 {a : Nat} (h : IsABand 0 3 192 a) : maskedEven 2000003 aEm_0_3_192 aFast_0_3_192 a = true := by
  have hf := hAFast_0_3_192 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_192 hv4 hv64 hpar hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_1_192 hb.2.1), hf, Bool.and_self]
  · have hb := hABit_0_2_192 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_192 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_192 {a : Nat} (h : IsABand 0 3 192 a) : maskedEvenRev 2000003 aEmR_0_3_192 aFast_0_3_192 a = true := by
  have hf := hAFast_0_3_192 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_1_192 hv4 hv64 hpar hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_1_192 hb.2.2, hf, Bool.and_self]
  · have hb := hABit_0_2_192 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_192 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_208 {a : Nat} (h : IsABand 0 3 208 a) : aFast_0_3_208 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_208 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 4 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_208 hb.1) (Or.inr ((oNsOrbEq_4 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_208 {a : Nat} (h : IsABand 0 3 208 a) : maskedEven 2000003 aEm_0_3_208 aFast_0_3_208 a = true := by
  have hf := hAFast_0_3_208 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_208 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_208 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_208 {a : Nat} (h : IsABand 0 3 208 a) : maskedEvenRev 2000003 aEmR_0_3_208 aFast_0_3_208 a = true := by
  have hf := hAFast_0_3_208 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_208 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_208 hb.2.2, hf, Bool.and_self]
theorem hAFast_0_3_224 {a : Nat} (h : IsABand 0 3 224 a) : aFast_0_3_224 a = true := by
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, hpar, huo, rfl, hu⟩ | ⟨hv4, hv64, huo, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_224 hv4 hv64 hra hlt hu
    have horb : orbit15 (u % 240) = 4 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
    exact aOracleAll_sound (by omega) huo (bitAtFast_of_and_eq hA2Uni_0_2_224 hb.1) (Or.inr ((oNsOrbEq_4 (Nat.mod_lt u (by decide)) horb) ▸ hu))
theorem hAFwd_0_3_224 {a : Nat} (h : IsABand 0 3 224 a) : maskedEven 2000003 aEm_0_3_224 aFast_0_3_224 a = true := by
  have hf := hAFast_0_3_224 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_224 hv4 hv64 hra hlt hu
    simp only [maskedEven, (bitAtFast_eq _ _) ▸ (bitAtFast_of_and_eq hAFUni_0_2_224 hb.2.1), hf, Bool.and_self]
theorem hARev_0_3_224 {a : Nat} (h : IsABand 0 3 224 a) : maskedEvenRev 2000003 aEmR_0_3_224 aFast_0_3_224 a = true := by
  have hf := hAFast_0_3_224 h
  obtain ⟨⟨v, u, hcase⟩, hlt, hra⟩ := h
  rcases hcase with ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, hpar, _, rfl, hu⟩ | ⟨hv4, hv64, _, rfl, hu⟩
  · have hm := aSq_ra_mem_0 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hm := aSq_ra_mem_1 hv4 hv64 hpar hu; rw [hra] at hm; exact absurd hm (by decide)
  · have hb := hABit_0_2_224 hv4 hv64 hra hlt hu
    simp only [maskedEvenRev, bitAtFast_of_and_eq hARUni_0_2_224 hb.2.2, hf, Bool.and_self]
end JSP000780.Finite
