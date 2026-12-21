module
public import Erdos939.ADefs
public import Erdos939.AF_0_2_0
public import Erdos939.AF_0_2_112
public import Erdos939.AF_0_2_128
public import Erdos939.AF_0_2_144
public import Erdos939.AF_0_2_16
public import Erdos939.AF_0_2_160
public import Erdos939.AF_0_2_176
public import Erdos939.AF_0_2_192
public import Erdos939.AF_0_2_208
public import Erdos939.AF_0_2_224
public import Erdos939.AF_0_2_32
public import Erdos939.AF_0_2_48
public import Erdos939.AF_0_2_64
public import Erdos939.AF_0_2_80
public import Erdos939.AF_0_2_96
public import Erdos939.AO_0_2_0
public import Erdos939.AO_0_2_1
public import Erdos939.AO_0_2_2
public import Erdos939.AO_0_2_3
public import Erdos939.AO_0_2_4
public import Erdos939.AOk_0_2
public import Erdos939.AOrbEq
public import Erdos939.AR_0_2_0
public import Erdos939.AR_0_2_112
public import Erdos939.AR_0_2_128
public import Erdos939.AR_0_2_144
public import Erdos939.AR_0_2_16
public import Erdos939.AR_0_2_160
public import Erdos939.AR_0_2_176
public import Erdos939.AR_0_2_192
public import Erdos939.AR_0_2_208
public import Erdos939.AR_0_2_224
public import Erdos939.AR_0_2_32
public import Erdos939.AR_0_2_48
public import Erdos939.AR_0_2_64
public import Erdos939.AR_0_2_80
public import Erdos939.AR_0_2_96

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hAFast_0_2_0 {a : Nat} (h : IsABand 0 2 0 a) : aFast_0_2_0 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_0 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 0 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_0 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_0 {a : Nat} (h : IsABand 0 2 0 a) : maskedEven 2000003 aEm_0_2_0 aFast_0_2_0 a = true := by
  have hf := hAFast_0_2_0 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_0 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hAFast_0_2_16 {a : Nat} (h : IsABand 0 2 16 a) : aFast_0_2_16 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_16 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_16 {a : Nat} (h : IsABand 0 2 16 a) : maskedEven 2000003 aEm_0_2_16 aFast_0_2_16 a = true := by
  have hf := hAFast_0_2_16 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_16 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_16 {a : Nat} (h : IsABand 0 2 16 a) : maskedEvenRev 2000003 aEmR_0_2_16 aFast_0_2_16 a = true := by
  have hf := hAFast_0_2_16 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_16 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_32 {a : Nat} (h : IsABand 0 2 32 a) : aFast_0_2_32 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_32 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_32 {a : Nat} (h : IsABand 0 2 32 a) : maskedEven 2000003 aEm_0_2_32 aFast_0_2_32 a = true := by
  have hf := hAFast_0_2_32 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_32 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_32 {a : Nat} (h : IsABand 0 2 32 a) : maskedEvenRev 2000003 aEmR_0_2_32 aFast_0_2_32 a = true := by
  have hf := hAFast_0_2_32 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_32 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_48 {a : Nat} (h : IsABand 0 2 48 a) : aFast_0_2_48 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_48 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_48 {a : Nat} (h : IsABand 0 2 48 a) : maskedEven 2000003 aEm_0_2_48 aFast_0_2_48 a = true := by
  have hf := hAFast_0_2_48 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_48 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_48 {a : Nat} (h : IsABand 0 2 48 a) : maskedEvenRev 2000003 aEmR_0_2_48 aFast_0_2_48 a = true := by
  have hf := hAFast_0_2_48 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_48 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_64 {a : Nat} (h : IsABand 0 2 64 a) : aFast_0_2_64 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_64 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_64 {a : Nat} (h : IsABand 0 2 64 a) : maskedEven 2000003 aEm_0_2_64 aFast_0_2_64 a = true := by
  have hf := hAFast_0_2_64 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_64 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_64 {a : Nat} (h : IsABand 0 2 64 a) : maskedEvenRev 2000003 aEmR_0_2_64 aFast_0_2_64 a = true := by
  have hf := hAFast_0_2_64 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_64 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_80 {a : Nat} (h : IsABand 0 2 80 a) : aFast_0_2_80 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_80 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 1 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_1 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_80 {a : Nat} (h : IsABand 0 2 80 a) : maskedEven 2000003 aEm_0_2_80 aFast_0_2_80 a = true := by
  have hf := hAFast_0_2_80 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_80 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_80 {a : Nat} (h : IsABand 0 2 80 a) : maskedEvenRev 2000003 aEmR_0_2_80 aFast_0_2_80 a = true := by
  have hf := hAFast_0_2_80 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_80 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_96 {a : Nat} (h : IsABand 0 2 96 a) : aFast_0_2_96 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_96 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_96 {a : Nat} (h : IsABand 0 2 96 a) : maskedEven 2000003 aEm_0_2_96 aFast_0_2_96 a = true := by
  have hf := hAFast_0_2_96 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_96 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_96 {a : Nat} (h : IsABand 0 2 96 a) : maskedEvenRev 2000003 aEmR_0_2_96 aFast_0_2_96 a = true := by
  have hf := hAFast_0_2_96 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_96 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_112 {a : Nat} (h : IsABand 0 2 112 a) : aFast_0_2_112 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_112 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 4 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_4 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_112 {a : Nat} (h : IsABand 0 2 112 a) : maskedEven 2000003 aEm_0_2_112 aFast_0_2_112 a = true := by
  have hf := hAFast_0_2_112 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_112 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_112 {a : Nat} (h : IsABand 0 2 112 a) : maskedEvenRev 2000003 aEmR_0_2_112 aFast_0_2_112 a = true := by
  have hf := hAFast_0_2_112 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_112 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_128 {a : Nat} (h : IsABand 0 2 128 a) : aFast_0_2_128 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_128 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_128 {a : Nat} (h : IsABand 0 2 128 a) : maskedEven 2000003 aEm_0_2_128 aFast_0_2_128 a = true := by
  have hf := hAFast_0_2_128 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_128 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_128 {a : Nat} (h : IsABand 0 2 128 a) : maskedEvenRev 2000003 aEmR_0_2_128 aFast_0_2_128 a = true := by
  have hf := hAFast_0_2_128 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_128 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_144 {a : Nat} (h : IsABand 0 2 144 a) : aFast_0_2_144 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_144 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_144 {a : Nat} (h : IsABand 0 2 144 a) : maskedEven 2000003 aEm_0_2_144 aFast_0_2_144 a = true := by
  have hf := hAFast_0_2_144 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_144 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_144 {a : Nat} (h : IsABand 0 2 144 a) : maskedEvenRev 2000003 aEmR_0_2_144 aFast_0_2_144 a = true := by
  have hf := hAFast_0_2_144 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_144 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_160 {a : Nat} (h : IsABand 0 2 160 a) : aFast_0_2_160 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_160 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 1 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_1 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_160 {a : Nat} (h : IsABand 0 2 160 a) : maskedEven 2000003 aEm_0_2_160 aFast_0_2_160 a = true := by
  have hf := hAFast_0_2_160 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_160 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_160 {a : Nat} (h : IsABand 0 2 160 a) : maskedEvenRev 2000003 aEmR_0_2_160 aFast_0_2_160 a = true := by
  have hf := hAFast_0_2_160 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_160 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_176 {a : Nat} (h : IsABand 0 2 176 a) : aFast_0_2_176 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_176 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 4 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_4 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_176 {a : Nat} (h : IsABand 0 2 176 a) : maskedEven 2000003 aEm_0_2_176 aFast_0_2_176 a = true := by
  have hf := hAFast_0_2_176 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_176 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_176 {a : Nat} (h : IsABand 0 2 176 a) : maskedEvenRev 2000003 aEmR_0_2_176 aFast_0_2_176 a = true := by
  have hf := hAFast_0_2_176 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_176 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_192 {a : Nat} (h : IsABand 0 2 192 a) : aFast_0_2_192 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_192 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_192 {a : Nat} (h : IsABand 0 2 192 a) : maskedEven 2000003 aEm_0_2_192 aFast_0_2_192 a = true := by
  have hf := hAFast_0_2_192 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_192 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_192 {a : Nat} (h : IsABand 0 2 192 a) : maskedEvenRev 2000003 aEmR_0_2_192 aFast_0_2_192 a = true := by
  have hf := hAFast_0_2_192 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_192 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_208 {a : Nat} (h : IsABand 0 2 208 a) : aFast_0_2_208 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_208 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 4 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_4 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_208 {a : Nat} (h : IsABand 0 2 208 a) : maskedEven 2000003 aEm_0_2_208 aFast_0_2_208 a = true := by
  have hf := hAFast_0_2_208 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_208 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_208 {a : Nat} (h : IsABand 0 2 208 a) : maskedEvenRev 2000003 aEmR_0_2_208 aFast_0_2_208 a = true := by
  have hf := hAFast_0_2_208 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_208 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_0_2_224 {a : Nat} (h : IsABand 0 2 224 a) : aFast_0_2_224 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_224 hv4 hv64 hra hlt hu
  have horb : orbit15 (u % 240) = 4 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inl rfl) hb.1 ((oNsOrbEq_4 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_0_2_224 {a : Nat} (h : IsABand 0 2 224 a) : maskedEven 2000003 aEm_0_2_224 aFast_0_2_224 a = true := by
  have hf := hAFast_0_2_224 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_224 hv4 hv64 hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_0_2_224 {a : Nat} (h : IsABand 0 2 224 a) : maskedEvenRev 2000003 aEmR_0_2_224 aFast_0_2_224 a = true := by
  have hf := hAFast_0_2_224 h
  obtain ⟨⟨v, u, hv4, hv64, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_0_2_224 hv4 hv64 hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
end JSP000780.Finite
