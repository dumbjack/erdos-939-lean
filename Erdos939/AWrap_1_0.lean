module
public import Erdos939.ADefs
public import Erdos939.AF_1_0_144
public import Erdos939.AF_1_0_16
public import Erdos939.AF_1_0_160
public import Erdos939.AF_1_0_64
public import Erdos939.AF_1_0_96
public import Erdos939.AO_1_0_0
public import Erdos939.AO_1_0_1
public import Erdos939.AO_1_0_2
public import Erdos939.AO_1_0_3
public import Erdos939.AOk_1_0
public import Erdos939.AOrbEq
public import Erdos939.AR_1_0_0
public import Erdos939.AR_1_0_144
public import Erdos939.AR_1_0_16
public import Erdos939.AR_1_0_160
public import Erdos939.AR_1_0_64
public import Erdos939.AR_1_0_96

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hAFast_1_0_0 {a : Nat} (h : IsABand 1 0 0 a) : aFast_1_0_0 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_0_0 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 0 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_0 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFast_1_0_16 {a : Nat} (h : IsABand 1 0 16 a) : aFast_1_0_16 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_0_16 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hARev_1_0_16 {a : Nat} (h : IsABand 1 0 16 a) : maskedEvenRev 2000003 aEmR_1_0_16 aFast_1_0_16 a = true := by
  have hf := hAFast_1_0_16 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_0_16 hv4 hv64 hpar hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_1_0_64 {a : Nat} (h : IsABand 1 0 64 a) : aFast_1_0_64 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_0_64 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_3 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hARev_1_0_64 {a : Nat} (h : IsABand 1 0 64 a) : maskedEvenRev 2000003 aEmR_1_0_64 aFast_1_0_64 a = true := by
  have hf := hAFast_1_0_64 h
  obtain ⟨⟨v, u, hv4, hv64, hpar, _, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_0_64 hv4 hv64 hpar hra hlt hu
  simp only [maskedEvenRev, hb.2.2, hf, Bool.and_self]
theorem hAFast_1_0_96 {a : Nat} (h : IsABand 1 0 96 a) : aFast_1_0_96 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_0_96 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFast_1_0_144 {a : Nat} (h : IsABand 1 0 144 a) : aFast_1_0_144 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_0_144 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_2 (Nat.mod_lt u (by decide)) horb) ▸ hu)
theorem hAFast_1_0_160 {a : Nat} (h : IsABand 1 0 160 a) : aFast_1_0_160 a = true := by
  obtain ⟨⟨v, u, hv4, hv64, hpar, huo, rfl, hu⟩, hlt, hra⟩ := h
  have hb := hABit_1_0_160 hv4 hv64 hpar hra hlt hu
  have horb : orbit15 (u % 240) = 1 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  exact aOraclePar_sound (by omega) huo (Or.inr hpar) hb.1 ((oSqOrbEq_1 (Nat.mod_lt u (by decide)) horb) ▸ hu)
end JSP000780.Finite
