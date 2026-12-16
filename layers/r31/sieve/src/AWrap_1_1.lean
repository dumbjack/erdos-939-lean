import ADefs
import AF_1_1_0
import AF_1_1_128
import AF_1_1_192
import AF_1_1_32
import AF_1_1_48
import AF_1_1_80
import AO_1_1_0
import AO_1_1_1
import AO_1_1_2
import AO_1_1_3
import AOk_1_1
import AOrbEq
import AR_1_1_0
import AR_1_1_128
import AR_1_1_192
import AR_1_1_32
import AR_1_1_48
import AR_1_1_80
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hAFast_1_1_0 {a : Nat} (h : IsABand 1 1 0 a) : aFast_1_1_0 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_0 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 0 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_0 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_1_1_0 {a : Nat} (h : IsABand 1 1 0 a) : maskedEven 2000003 aEm_1_1_0 aFast_1_1_0 a = true := by
  have hf := hAFast_1_1_0 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_0 hv4 hv64 hpar hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hAFast_1_1_32 {a : Nat} (h : IsABand 1 1 32 a) : aFast_1_1_32 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_32 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_1_1_32 {a : Nat} (h : IsABand 1 1 32 a) : maskedEven 2000003 aEm_1_1_32 aFast_1_1_32 a = true := by
  have hf := hAFast_1_1_32 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_32 hv4 hv64 hpar hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_1_1_32 {a : Nat} (h : IsABand 1 1 32 a) : maskedEvenRev 2000003 aEmR_1_1_32 aFast_1_1_32 a = true := by
  have hf := hAFast_1_1_32 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_32 hv4 hv64 hpar hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_1_1_48 {a : Nat} (h : IsABand 1 1 48 a) : aFast_1_1_48 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_48 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_1_1_48 {a : Nat} (h : IsABand 1 1 48 a) : maskedEven 2000003 aEm_1_1_48 aFast_1_1_48 a = true := by
  have hf := hAFast_1_1_48 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_48 hv4 hv64 hpar hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_1_1_48 {a : Nat} (h : IsABand 1 1 48 a) : maskedEvenRev 2000003 aEmR_1_1_48 aFast_1_1_48 a = true := by
  have hf := hAFast_1_1_48 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_48 hv4 hv64 hpar hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_1_1_80 {a : Nat} (h : IsABand 1 1 80 a) : aFast_1_1_80 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_80 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 1 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_1 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_1_1_80 {a : Nat} (h : IsABand 1 1 80 a) : maskedEven 2000003 aEm_1_1_80 aFast_1_1_80 a = true := by
  have hf := hAFast_1_1_80 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_80 hv4 hv64 hpar hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hAFast_1_1_128 {a : Nat} (h : IsABand 1 1 128 a) : aFast_1_1_128 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_128 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_1_1_128 {a : Nat} (h : IsABand 1 1 128 a) : maskedEven 2000003 aEm_1_1_128 aFast_1_1_128 a = true := by
  have hf := hAFast_1_1_128 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_128 hv4 hv64 hpar hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_1_1_128 {a : Nat} (h : IsABand 1 1 128 a) : maskedEvenRev 2000003 aEmR_1_1_128 aFast_1_1_128 a = true := by
  have hf := hAFast_1_1_128 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_128 hv4 hv64 hpar hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_1_1_192 {a : Nat} (h : IsABand 1 1 192 a) : aFast_1_1_192 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_192 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFwd_1_1_192 {a : Nat} (h : IsABand 1 1 192 a) : maskedEven 2000003 aEm_1_1_192 aFast_1_1_192 a = true := by
  have hf := hAFast_1_1_192 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_192 hv4 hv64 hpar hra hlt hu
  simp only [maskedEven, (bitAtFast_eq _ _) ▸ hb.2.1, hf, Bool.and_self]
theorem hARev_1_1_192 {a : Nat} (h : IsABand 1 1 192 a) : maskedEvenRev 2000003 aEmR_1_1_192 aFast_1_1_192 a = true := by
  have hf := hAFast_1_1_192 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_1_192 hv4 hv64 hpar hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
end JSP000780.Finite
