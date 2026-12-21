module
public import Erdos939.AF_1_0_144
public import Erdos939.AF_1_0_16
public import Erdos939.AF_1_0_160
public import Erdos939.AF_1_0_64
public import Erdos939.AF_1_0_96
public import Erdos939.AO_1_0_0
public import Erdos939.AO_1_0_1
public import Erdos939.AO_1_0_2
public import Erdos939.AO_1_0_3
public import Erdos939.AOk_0_0
public import Erdos939.AR_1_0_0
public import Erdos939.AR_1_0_144
public import Erdos939.AR_1_0_16
public import Erdos939.AR_1_0_160
public import Erdos939.AR_1_0_64
public import Erdos939.AR_1_0_96
public import Erdos939.ASh_1_0_0_0
public import Erdos939.ASh_1_0_0_1
public import Erdos939.ASh_1_0_144_0
public import Erdos939.ASh_1_0_144_1
public import Erdos939.ASh_1_0_144_2
public import Erdos939.ASh_1_0_144_3
public import Erdos939.ASh_1_0_160_0
public import Erdos939.ASh_1_0_160_1
public import Erdos939.ASh_1_0_160_2
public import Erdos939.ASh_1_0_16_0
public import Erdos939.ASh_1_0_16_1
public import Erdos939.ASh_1_0_16_2
public import Erdos939.ASh_1_0_16_3
public import Erdos939.ASh_1_0_64_0
public import Erdos939.ASh_1_0_64_1
public import Erdos939.ASh_1_0_64_2
public import Erdos939.ASh_1_0_64_3
public import Erdos939.ASh_1_0_96_0
public import Erdos939.ASh_1_0_96_1
public import Erdos939.ASh_1_0_96_2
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
public import Erdos939.OSqAll

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem sh_1_0_0_105 : shiftsInBandOK 2000003 524287 0 aEm2_1_0_0 aEmR_1_0_0 false true 36028797018963968 4611686018427387904 (shiftsFor 105 0 0) oSq105.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 2 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_0_0_105_0
  have hl : i = 1 := by omega
  subst hl; exact hASh_1_0_0_105_1
private theorem sh_1_0_0_225 : shiftsInBandOK 2000003 524287 0 aEm2_1_0_0 aEmR_1_0_0 false true 36028797018963968 4611686018427387904 (shiftsFor 225 0 0) oSq225.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 2 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_0_0_225_0
  have hl : i = 1 := by omega
  subst hl; exact hASh_1_0_0_225_1
theorem hABit_1_0_0 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 0) (hra : (2 ^ v * u) % 240 = 0) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_0_0 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEmR_1_0_0 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_0_0 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_0_0 hp.1, bitAtFast_of_and_eq hARSub_1_0_0 hp.2⟩
  have horb : orbit15 (u % 240) = 0 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 0) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 0 0).isEmpty = false := by cases hs : shiftsFor (u % 240) 0 0 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [105,225] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 0) && !(shiftsFor r 0 0).isEmpty then decide (r ∈ [105,225]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_0_105 (SearchTree.has_sound oSq105 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_0_225 (SearchTree.has_sound oSq225 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.2.1 rfl⟩
private theorem sh_1_0_16_1 : shiftsInBandOK 2000003 524287 aEm_1_0_16 aEm2_1_0_16 aEmR_1_0_16 true true 36028797018963968 4611686018427387904 (shiftsFor 1 16 0) oSq1.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 11 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_0_16_1_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_0_16_1_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_0_16_1_2
  by_cases h3 : i = 3
  · subst h3; exact hASh_1_0_16_1_3
  by_cases h4 : i = 4
  · subst h4; exact hASh_1_0_16_1_4
  by_cases h5 : i = 5
  · subst h5; exact hASh_1_0_16_1_5
  by_cases h6 : i = 6
  · subst h6; exact hASh_1_0_16_1_6
  by_cases h7 : i = 7
  · subst h7; exact hASh_1_0_16_1_7
  by_cases h8 : i = 8
  · subst h8; exact hASh_1_0_16_1_8
  by_cases h9 : i = 9
  · subst h9; exact hASh_1_0_16_1_9
  have hl : i = 10 := by omega
  subst hl; exact hASh_1_0_16_1_10
private theorem sh_1_0_16_49 : shiftsInBandOK 2000003 524287 aEm_1_0_16 aEm2_1_0_16 aEmR_1_0_16 true true 36028797018963968 4611686018427387904 (shiftsFor 49 16 0) oSq49.values = true := hASh_1_0_16_49_0
private theorem sh_1_0_16_121 : shiftsInBandOK 2000003 524287 aEm_1_0_16 aEm2_1_0_16 aEmR_1_0_16 true true 36028797018963968 4611686018427387904 (shiftsFor 121 16 0) oSq121.values = true := hASh_1_0_16_121_0
private theorem sh_1_0_16_169 : shiftsInBandOK 2000003 524287 aEm_1_0_16 aEm2_1_0_16 aEmR_1_0_16 true true 36028797018963968 4611686018427387904 (shiftsFor 169 16 0) oSq169.values = true := hASh_1_0_16_169_0
theorem hABit_1_0_16 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 0) (hra : (2 ^ v * u) % 240 = 16) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_0_16 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEm_1_0_16 ((2 ^ v * u) % 2000003) = true ∧ bitAtFast aEmR_1_0_16 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_0_16 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_0_16 hp.1, bitAtFast_of_and_eq hAFSub_1_0_16 hp.2.1, bitAtFast_of_and_eq hARSub_1_0_16 hp.2.2⟩
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 0) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 16 0).isEmpty = false := by cases hs : shiftsFor (u % 240) 16 0 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [1,49,121,169] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 3) && !(shiftsFor r 16 0).isEmpty then decide (r ∈ [1,49,121,169]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1 | he_2 | he_3
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_16_1 (SearchTree.has_sound oSq1 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_16_49 (SearchTree.has_sound oSq49 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_2] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_16_121 (SearchTree.has_sound oSq121 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_3] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_16_169 (SearchTree.has_sound oSq169 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
private theorem sh_1_0_64_1 : shiftsInBandOK 2000003 524287 aEm_1_0_64 aEm2_1_0_64 aEmR_1_0_64 true true 36028797018963968 4611686018427387904 (shiftsFor 1 64 0) oSq1.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 11 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_0_64_1_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_0_64_1_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_0_64_1_2
  by_cases h3 : i = 3
  · subst h3; exact hASh_1_0_64_1_3
  by_cases h4 : i = 4
  · subst h4; exact hASh_1_0_64_1_4
  by_cases h5 : i = 5
  · subst h5; exact hASh_1_0_64_1_5
  by_cases h6 : i = 6
  · subst h6; exact hASh_1_0_64_1_6
  by_cases h7 : i = 7
  · subst h7; exact hASh_1_0_64_1_7
  by_cases h8 : i = 8
  · subst h8; exact hASh_1_0_64_1_8
  by_cases h9 : i = 9
  · subst h9; exact hASh_1_0_64_1_9
  have hl : i = 10 := by omega
  subst hl; exact hASh_1_0_64_1_10
private theorem sh_1_0_64_49 : shiftsInBandOK 2000003 524287 aEm_1_0_64 aEm2_1_0_64 aEmR_1_0_64 true true 36028797018963968 4611686018427387904 (shiftsFor 49 64 0) oSq49.values = true := hASh_1_0_64_49_0
private theorem sh_1_0_64_121 : shiftsInBandOK 2000003 524287 aEm_1_0_64 aEm2_1_0_64 aEmR_1_0_64 true true 36028797018963968 4611686018427387904 (shiftsFor 121 64 0) oSq121.values = true := hASh_1_0_64_121_0
private theorem sh_1_0_64_169 : shiftsInBandOK 2000003 524287 aEm_1_0_64 aEm2_1_0_64 aEmR_1_0_64 true true 36028797018963968 4611686018427387904 (shiftsFor 169 64 0) oSq169.values = true := hASh_1_0_64_169_0
theorem hABit_1_0_64 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 0) (hra : (2 ^ v * u) % 240 = 64) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_0_64 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEm_1_0_64 ((2 ^ v * u) % 2000003) = true ∧ bitAtFast aEmR_1_0_64 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_0_64 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_0_64 hp.1, bitAtFast_of_and_eq hAFSub_1_0_64 hp.2.1, bitAtFast_of_and_eq hARSub_1_0_64 hp.2.2⟩
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 0) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 64 0).isEmpty = false := by cases hs : shiftsFor (u % 240) 64 0 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [1,49,121,169] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 3) && !(shiftsFor r 64 0).isEmpty then decide (r ∈ [1,49,121,169]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1 | he_2 | he_3
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_64_1 (SearchTree.has_sound oSq1 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_64_49 (SearchTree.has_sound oSq49 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_2] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_64_121 (SearchTree.has_sound oSq121 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_3] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_64_169 (SearchTree.has_sound oSq169 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
private theorem sh_1_0_96_9 : shiftsInBandOK 2000003 524287 aEm_1_0_96 aEm2_1_0_96 aEmR_1_0_96 true true 36028797018963968 4611686018427387904 (shiftsFor 9 96 0) oSq9.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 4 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_0_96_9_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_0_96_9_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_0_96_9_2
  have hl : i = 3 := by omega
  subst hl; exact hASh_1_0_96_9_3
private theorem sh_1_0_96_81 : shiftsInBandOK 2000003 524287 aEm_1_0_96 aEm2_1_0_96 aEmR_1_0_96 true true 36028797018963968 4611686018427387904 (shiftsFor 81 96 0) oSq81.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 6 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_0_96_81_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_0_96_81_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_0_96_81_2
  by_cases h3 : i = 3
  · subst h3; exact hASh_1_0_96_81_3
  by_cases h4 : i = 4
  · subst h4; exact hASh_1_0_96_81_4
  have hl : i = 5 := by omega
  subst hl; exact hASh_1_0_96_81_5
private theorem sh_1_0_96_129 : shiftsInBandOK 2000003 524287 aEm_1_0_96 aEm2_1_0_96 aEmR_1_0_96 true true 36028797018963968 4611686018427387904 (shiftsFor 129 96 0) oSq129.values = true := hASh_1_0_96_129_0
private theorem sh_1_0_96_201 : shiftsInBandOK 2000003 524287 aEm_1_0_96 aEm2_1_0_96 aEmR_1_0_96 true true 36028797018963968 4611686018427387904 (shiftsFor 201 96 0) oSq201.values = true := hASh_1_0_96_201_0
theorem hABit_1_0_96 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 0) (hra : (2 ^ v * u) % 240 = 96) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_0_96 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEm_1_0_96 ((2 ^ v * u) % 2000003) = true ∧ bitAtFast aEmR_1_0_96 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_0_96 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_0_96 hp.1, bitAtFast_of_and_eq hAFSub_1_0_96 hp.2.1, bitAtFast_of_and_eq hARSub_1_0_96 hp.2.2⟩
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 0) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 96 0).isEmpty = false := by cases hs : shiftsFor (u % 240) 96 0 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [9,81,129,201] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 2) && !(shiftsFor r 96 0).isEmpty then decide (r ∈ [9,81,129,201]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1 | he_2 | he_3
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_96_9 (SearchTree.has_sound oSq9 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_96_81 (SearchTree.has_sound oSq81 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_2] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_96_129 (SearchTree.has_sound oSq129 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_3] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_96_201 (SearchTree.has_sound oSq201 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
private theorem sh_1_0_144_9 : shiftsInBandOK 2000003 524287 aEm_1_0_144 aEm2_1_0_144 aEmR_1_0_144 true true 36028797018963968 4611686018427387904 (shiftsFor 9 144 0) oSq9.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 4 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_0_144_9_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_0_144_9_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_0_144_9_2
  have hl : i = 3 := by omega
  subst hl; exact hASh_1_0_144_9_3
private theorem sh_1_0_144_81 : shiftsInBandOK 2000003 524287 aEm_1_0_144 aEm2_1_0_144 aEmR_1_0_144 true true 36028797018963968 4611686018427387904 (shiftsFor 81 144 0) oSq81.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 6 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_0_144_81_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_0_144_81_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_0_144_81_2
  by_cases h3 : i = 3
  · subst h3; exact hASh_1_0_144_81_3
  by_cases h4 : i = 4
  · subst h4; exact hASh_1_0_144_81_4
  have hl : i = 5 := by omega
  subst hl; exact hASh_1_0_144_81_5
private theorem sh_1_0_144_129 : shiftsInBandOK 2000003 524287 aEm_1_0_144 aEm2_1_0_144 aEmR_1_0_144 true true 36028797018963968 4611686018427387904 (shiftsFor 129 144 0) oSq129.values = true := hASh_1_0_144_129_0
private theorem sh_1_0_144_201 : shiftsInBandOK 2000003 524287 aEm_1_0_144 aEm2_1_0_144 aEmR_1_0_144 true true 36028797018963968 4611686018427387904 (shiftsFor 201 144 0) oSq201.values = true := hASh_1_0_144_201_0
theorem hABit_1_0_144 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 0) (hra : (2 ^ v * u) % 240 = 144) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_0_144 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEm_1_0_144 ((2 ^ v * u) % 2000003) = true ∧ bitAtFast aEmR_1_0_144 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_0_144 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_0_144 hp.1, bitAtFast_of_and_eq hAFSub_1_0_144 hp.2.1, bitAtFast_of_and_eq hARSub_1_0_144 hp.2.2⟩
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 0) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 144 0).isEmpty = false := by cases hs : shiftsFor (u % 240) 144 0 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [9,81,129,201] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 2) && !(shiftsFor r 144 0).isEmpty then decide (r ∈ [9,81,129,201]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1 | he_2 | he_3
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_144_9 (SearchTree.has_sound oSq9 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_144_81 (SearchTree.has_sound oSq81 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_2] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_144_129 (SearchTree.has_sound oSq129 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_3] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_144_201 (SearchTree.has_sound oSq201 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
private theorem sh_1_0_160_25 : shiftsInBandOK 2000003 524287 aEm_1_0_160 aEm2_1_0_160 aEmR_1_0_160 true true 36028797018963968 4611686018427387904 (shiftsFor 25 160 0) oSq25.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 2 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_0_160_25_0
  have hl : i = 1 := by omega
  subst hl; exact hASh_1_0_160_25_1
private theorem sh_1_0_160_145 : shiftsInBandOK 2000003 524287 aEm_1_0_160 aEm2_1_0_160 aEmR_1_0_160 true true 36028797018963968 4611686018427387904 (shiftsFor 145 160 0) oSq145.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 3 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_0_160_145_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_0_160_145_1
  have hl : i = 2 := by omega
  subst hl; exact hASh_1_0_160_145_2
theorem hABit_1_0_160 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 0) (hra : (2 ^ v * u) % 240 = 160) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_0_160 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEm_1_0_160 ((2 ^ v * u) % 2000003) = true ∧ bitAtFast aEmR_1_0_160 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_0_160 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_0_160 hp.1, bitAtFast_of_and_eq hAFSub_1_0_160 hp.2.1, bitAtFast_of_and_eq hARSub_1_0_160 hp.2.2⟩
  have horb : orbit15 (u % 240) = 1 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 0) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 160 0).isEmpty = false := by cases hs : shiftsFor (u % 240) 160 0 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [25,145] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 1) && !(shiftsFor r 160 0).isEmpty then decide (r ∈ [25,145]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_160_25 (SearchTree.has_sound oSq25 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_0_160_145 (SearchTree.has_sound oSq145 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
end JSP000780.Finite
