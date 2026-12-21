module
public import Erdos939.AF_1_1_0
public import Erdos939.AF_1_1_128
public import Erdos939.AF_1_1_192
public import Erdos939.AF_1_1_32
public import Erdos939.AF_1_1_48
public import Erdos939.AF_1_1_80
public import Erdos939.AO_1_1_0
public import Erdos939.AO_1_1_1
public import Erdos939.AO_1_1_2
public import Erdos939.AO_1_1_3
public import Erdos939.AOk_0_1
public import Erdos939.AR_1_1_0
public import Erdos939.AR_1_1_128
public import Erdos939.AR_1_1_192
public import Erdos939.AR_1_1_32
public import Erdos939.AR_1_1_48
public import Erdos939.AR_1_1_80
public import Erdos939.ASh_1_1_0_0
public import Erdos939.ASh_1_1_0_1
public import Erdos939.ASh_1_1_128_0
public import Erdos939.ASh_1_1_128_1
public import Erdos939.ASh_1_1_128_2
public import Erdos939.ASh_1_1_192_0
public import Erdos939.ASh_1_1_192_1
public import Erdos939.ASh_1_1_192_2
public import Erdos939.ASh_1_1_32_0
public import Erdos939.ASh_1_1_32_1
public import Erdos939.ASh_1_1_32_2
public import Erdos939.ASh_1_1_32_3
public import Erdos939.ASh_1_1_48_0
public import Erdos939.ASh_1_1_48_1
public import Erdos939.ASh_1_1_48_2
public import Erdos939.ASh_1_1_80_0
public import Erdos939.ASh_1_1_80_1
public import Erdos939.ASh_1_1_80_2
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

private theorem sh_1_1_0_105 : shiftsInBandOK 2000003 524287 aEm_1_1_0 aEm2_1_1_0 aEmR_1_1_0 true true 36028797018963968 4611686018427387904 (shiftsFor 105 0 1) oSq105.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 2 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_1_0_105_0
  have hl : i = 1 := by omega
  subst hl; exact hASh_1_1_0_105_1
private theorem sh_1_1_0_225 : shiftsInBandOK 2000003 524287 aEm_1_1_0 aEm2_1_1_0 aEmR_1_1_0 true true 36028797018963968 4611686018427387904 (shiftsFor 225 0 1) oSq225.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 2 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_1_0_225_0
  have hl : i = 1 := by omega
  subst hl; exact hASh_1_1_0_225_1
theorem hABit_1_1_0 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 1) (hra : (2 ^ v * u) % 240 = 0) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_1_0 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEm_1_1_0 ((2 ^ v * u) % 2000003) = true ∧ bitAtFast aEmR_1_1_0 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_1_0 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_1_0 hp.1, bitAtFast_of_and_eq hAFSub_1_1_0 hp.2.1, bitAtFast_of_and_eq hARSub_1_1_0 hp.2.2⟩
  have horb : orbit15 (u % 240) = 0 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 1) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 0 1).isEmpty = false := by cases hs : shiftsFor (u % 240) 0 1 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [105,225] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 0) && !(shiftsFor r 0 1).isEmpty then decide (r ∈ [105,225]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_0_105 (SearchTree.has_sound oSq105 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_0_225 (SearchTree.has_sound oSq225 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
private theorem sh_1_1_32_1 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 1 32 1) oSq1.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 11 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_1_32_1_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_1_32_1_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_1_32_1_2
  by_cases h3 : i = 3
  · subst h3; exact hASh_1_1_32_1_3
  by_cases h4 : i = 4
  · subst h4; exact hASh_1_1_32_1_4
  by_cases h5 : i = 5
  · subst h5; exact hASh_1_1_32_1_5
  by_cases h6 : i = 6
  · subst h6; exact hASh_1_1_32_1_6
  by_cases h7 : i = 7
  · subst h7; exact hASh_1_1_32_1_7
  by_cases h8 : i = 8
  · subst h8; exact hASh_1_1_32_1_8
  by_cases h9 : i = 9
  · subst h9; exact hASh_1_1_32_1_9
  have hl : i = 10 := by omega
  subst hl; exact hASh_1_1_32_1_10
private theorem sh_1_1_32_49 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 49 32 1) oSq49.values = true := hASh_1_1_32_49_0
private theorem sh_1_1_32_121 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 121 32 1) oSq121.values = true := hASh_1_1_32_121_0
private theorem sh_1_1_32_169 : shiftsInBandOK 2000003 524287 aEm_1_1_32 aEm2_1_1_32 aEmR_1_1_32 true true 36028797018963968 4611686018427387904 (shiftsFor 169 32 1) oSq169.values = true := hASh_1_1_32_169_0
theorem hABit_1_1_32 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 1) (hra : (2 ^ v * u) % 240 = 32) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_1_32 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEm_1_1_32 ((2 ^ v * u) % 2000003) = true ∧ bitAtFast aEmR_1_1_32 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_1_32 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_1_32 hp.1, bitAtFast_of_and_eq hAFSub_1_1_32 hp.2.1, bitAtFast_of_and_eq hARSub_1_1_32 hp.2.2⟩
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 1) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 32 1).isEmpty = false := by cases hs : shiftsFor (u % 240) 32 1 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [1,49,121,169] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 3) && !(shiftsFor r 32 1).isEmpty then decide (r ∈ [1,49,121,169]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1 | he_2 | he_3
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_32_1 (SearchTree.has_sound oSq1 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_32_49 (SearchTree.has_sound oSq49 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_2] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_32_121 (SearchTree.has_sound oSq121 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_3] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_32_169 (SearchTree.has_sound oSq169 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
private theorem sh_1_1_48_9 : shiftsInBandOK 2000003 524287 aEm_1_1_48 aEm2_1_1_48 aEmR_1_1_48 true true 36028797018963968 4611686018427387904 (shiftsFor 9 48 1) oSq9.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 4 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_1_48_9_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_1_48_9_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_1_48_9_2
  have hl : i = 3 := by omega
  subst hl; exact hASh_1_1_48_9_3
private theorem sh_1_1_48_81 : shiftsInBandOK 2000003 524287 aEm_1_1_48 aEm2_1_1_48 aEmR_1_1_48 true true 36028797018963968 4611686018427387904 (shiftsFor 81 48 1) oSq81.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 6 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_1_48_81_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_1_48_81_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_1_48_81_2
  by_cases h3 : i = 3
  · subst h3; exact hASh_1_1_48_81_3
  by_cases h4 : i = 4
  · subst h4; exact hASh_1_1_48_81_4
  have hl : i = 5 := by omega
  subst hl; exact hASh_1_1_48_81_5
private theorem sh_1_1_48_129 : shiftsInBandOK 2000003 524287 aEm_1_1_48 aEm2_1_1_48 aEmR_1_1_48 true true 36028797018963968 4611686018427387904 (shiftsFor 129 48 1) oSq129.values = true := hASh_1_1_48_129_0
private theorem sh_1_1_48_201 : shiftsInBandOK 2000003 524287 aEm_1_1_48 aEm2_1_1_48 aEmR_1_1_48 true true 36028797018963968 4611686018427387904 (shiftsFor 201 48 1) oSq201.values = true := hASh_1_1_48_201_0
theorem hABit_1_1_48 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 1) (hra : (2 ^ v * u) % 240 = 48) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_1_48 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEm_1_1_48 ((2 ^ v * u) % 2000003) = true ∧ bitAtFast aEmR_1_1_48 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_1_48 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_1_48 hp.1, bitAtFast_of_and_eq hAFSub_1_1_48 hp.2.1, bitAtFast_of_and_eq hARSub_1_1_48 hp.2.2⟩
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 1) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 48 1).isEmpty = false := by cases hs : shiftsFor (u % 240) 48 1 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [9,81,129,201] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 2) && !(shiftsFor r 48 1).isEmpty then decide (r ∈ [9,81,129,201]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1 | he_2 | he_3
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_48_9 (SearchTree.has_sound oSq9 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_48_81 (SearchTree.has_sound oSq81 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_2] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_48_129 (SearchTree.has_sound oSq129 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_3] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_48_201 (SearchTree.has_sound oSq201 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
private theorem sh_1_1_80_25 : shiftsInBandOK 2000003 524287 aEm_1_1_80 aEm2_1_1_80 aEmR_1_1_80 true true 36028797018963968 4611686018427387904 (shiftsFor 25 80 1) oSq25.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 2 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_1_80_25_0
  have hl : i = 1 := by omega
  subst hl; exact hASh_1_1_80_25_1
private theorem sh_1_1_80_145 : shiftsInBandOK 2000003 524287 aEm_1_1_80 aEm2_1_1_80 aEmR_1_1_80 true true 36028797018963968 4611686018427387904 (shiftsFor 145 80 1) oSq145.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 3 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_1_80_145_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_1_80_145_1
  have hl : i = 2 := by omega
  subst hl; exact hASh_1_1_80_145_2
theorem hABit_1_1_80 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 1) (hra : (2 ^ v * u) % 240 = 80) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_1_80 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEm_1_1_80 ((2 ^ v * u) % 2000003) = true ∧ bitAtFast aEmR_1_1_80 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_1_80 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_1_80 hp.1, bitAtFast_of_and_eq hAFSub_1_1_80 hp.2.1, bitAtFast_of_and_eq hARSub_1_1_80 hp.2.2⟩
  have horb : orbit15 (u % 240) = 1 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 1) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 80 1).isEmpty = false := by cases hs : shiftsFor (u % 240) 80 1 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [25,145] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 1) && !(shiftsFor r 80 1).isEmpty then decide (r ∈ [25,145]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_80_25 (SearchTree.has_sound oSq25 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_80_145 (SearchTree.has_sound oSq145 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
private theorem sh_1_1_128_1 : shiftsInBandOK 2000003 524287 aEm_1_1_128 aEm2_1_1_128 aEmR_1_1_128 true true 36028797018963968 4611686018427387904 (shiftsFor 1 128 1) oSq1.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 11 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_1_128_1_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_1_128_1_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_1_128_1_2
  by_cases h3 : i = 3
  · subst h3; exact hASh_1_1_128_1_3
  by_cases h4 : i = 4
  · subst h4; exact hASh_1_1_128_1_4
  by_cases h5 : i = 5
  · subst h5; exact hASh_1_1_128_1_5
  by_cases h6 : i = 6
  · subst h6; exact hASh_1_1_128_1_6
  by_cases h7 : i = 7
  · subst h7; exact hASh_1_1_128_1_7
  by_cases h8 : i = 8
  · subst h8; exact hASh_1_1_128_1_8
  by_cases h9 : i = 9
  · subst h9; exact hASh_1_1_128_1_9
  have hl : i = 10 := by omega
  subst hl; exact hASh_1_1_128_1_10
private theorem sh_1_1_128_49 : shiftsInBandOK 2000003 524287 aEm_1_1_128 aEm2_1_1_128 aEmR_1_1_128 true true 36028797018963968 4611686018427387904 (shiftsFor 49 128 1) oSq49.values = true := hASh_1_1_128_49_0
private theorem sh_1_1_128_121 : shiftsInBandOK 2000003 524287 aEm_1_1_128 aEm2_1_1_128 aEmR_1_1_128 true true 36028797018963968 4611686018427387904 (shiftsFor 121 128 1) oSq121.values = true := hASh_1_1_128_121_0
private theorem sh_1_1_128_169 : shiftsInBandOK 2000003 524287 aEm_1_1_128 aEm2_1_1_128 aEmR_1_1_128 true true 36028797018963968 4611686018427387904 (shiftsFor 169 128 1) oSq169.values = true := hASh_1_1_128_169_0
theorem hABit_1_1_128 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 1) (hra : (2 ^ v * u) % 240 = 128) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_1_128 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEm_1_1_128 ((2 ^ v * u) % 2000003) = true ∧ bitAtFast aEmR_1_1_128 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_1_128 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_1_128 hp.1, bitAtFast_of_and_eq hAFSub_1_1_128 hp.2.1, bitAtFast_of_and_eq hARSub_1_1_128 hp.2.2⟩
  have horb : orbit15 (u % 240) = 3 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 1) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 128 1).isEmpty = false := by cases hs : shiftsFor (u % 240) 128 1 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [1,49,121,169] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 3) && !(shiftsFor r 128 1).isEmpty then decide (r ∈ [1,49,121,169]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1 | he_2 | he_3
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_128_1 (SearchTree.has_sound oSq1 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_128_49 (SearchTree.has_sound oSq49 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_2] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_128_121 (SearchTree.has_sound oSq121 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_3] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_128_169 (SearchTree.has_sound oSq169 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
private theorem sh_1_1_192_9 : shiftsInBandOK 2000003 524287 aEm_1_1_192 aEm2_1_1_192 aEmR_1_1_192 true true 36028797018963968 4611686018427387904 (shiftsFor 9 192 1) oSq9.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 4 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_1_192_9_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_1_192_9_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_1_192_9_2
  have hl : i = 3 := by omega
  subst hl; exact hASh_1_1_192_9_3
private theorem sh_1_1_192_81 : shiftsInBandOK 2000003 524287 aEm_1_1_192 aEm2_1_1_192 aEmR_1_1_192 true true 36028797018963968 4611686018427387904 (shiftsFor 81 192 1) oSq81.values = true := by
  refine shiftsInBandOK_of_chunks 2000 (by decide) 6 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact hASh_1_1_192_81_0
  by_cases h1 : i = 1
  · subst h1; exact hASh_1_1_192_81_1
  by_cases h2 : i = 2
  · subst h2; exact hASh_1_1_192_81_2
  by_cases h3 : i = 3
  · subst h3; exact hASh_1_1_192_81_3
  by_cases h4 : i = 4
  · subst h4; exact hASh_1_1_192_81_4
  have hl : i = 5 := by omega
  subst hl; exact hASh_1_1_192_81_5
private theorem sh_1_1_192_129 : shiftsInBandOK 2000003 524287 aEm_1_1_192 aEm2_1_1_192 aEmR_1_1_192 true true 36028797018963968 4611686018427387904 (shiftsFor 129 192 1) oSq129.values = true := hASh_1_1_192_129_0
private theorem sh_1_1_192_201 : shiftsInBandOK 2000003 524287 aEm_1_1_192 aEm2_1_1_192 aEmR_1_1_192 true true 36028797018963968 4611686018427387904 (shiftsFor 201 192 1) oSq201.values = true := hASh_1_1_192_201_0
theorem hABit_1_1_192 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hpar : v % 2 = 1) (hra : (2 ^ v * u) % 240 = 192) (hlt : 2 ^ v * u < 4611686018427387904) (hu : (oSqAll (u % 240)).has u = true) :
    bitAtFast aEm2_1_1_192 ((2 ^ v * u) % 524287) = true ∧ bitAtFast aEm_1_1_192 ((2 ^ v * u) % 2000003) = true ∧ bitAtFast aEmR_1_1_192 (diffShift 2000003 (2 ^ v * u)) = true := by
  by_cases hprev : 2 ^ v * u < 36028797018963968
  · have hp := hABit_0_1_192 hv4 hv64 hpar hra hprev hu
    exact ⟨bitAtFast_of_and_eq hA2Sub_1_1_192 hp.1, bitAtFast_of_and_eq hAFSub_1_1_192 hp.2.1, bitAtFast_of_and_eq hARSub_1_1_192 hp.2.2⟩
  have horb : orbit15 (u % 240) = 2 := by rw [orbit15_mod240, ← orbit15_pow_two_mul v u, ← orbit15_mod240, hra]; rfl
  have hv_m := mem_shiftsFor (par := 1) hv4 hv64 hra (Or.inr hpar)
  have hne : (shiftsFor (u % 240) 192 1).isEmpty = false := by cases hs : shiftsFor (u % 240) 192 1 with | nil => rw [hs] at hv_m; exact nomatch hv_m | cons _ _ => rfl
  have hru : u % 240 ∈ [9,81,129,201] := by
    have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun r => if decide (orbit15 r = 2) && !(shiftsFor r 192 1).isEmpty then decide (r ∈ [9,81,129,201]) else true) = true := by decide
    have h1 := List.all_eq_true.mp hchk _ (oSqAll_has_mem hu)
    simp only [horb, hne, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h1
    exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hru
  rcases hru with he_0 | he_1 | he_2 | he_3
  · rw [he_0] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_192_9 (SearchTree.has_sound oSq9 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_1] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_192_81 (SearchTree.has_sound oSq81 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_2] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_192_129 (SearchTree.has_sound oSq129 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
  · rw [he_3] at hu hv_m
    have hs := shiftsInBandOK_sound sh_1_1_192_201 (SearchTree.has_sound oSq201 u hu) hv_m (by omega) hlt
    exact ⟨hs.2.2, hs.1 rfl, hs.2.1 rfl⟩
end JSP000780.Finite
