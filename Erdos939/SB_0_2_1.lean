module
public import Erdos939.ADefs
public import Erdos939.AWrap_0_2
public import Erdos939.BT_0_0_0
public import Erdos939.BT_0_0_1
public import Erdos939.BT_0_0_2
public import Erdos939.BmBP_52
public import Erdos939.BmB_0_0_1
public import Erdos939.BmB_0_0_145
public import Erdos939.BmB_0_0_225
public import Erdos939.BmB_0_0_81
public import Erdos939.CT_0_1_0
public import Erdos939.CT_0_1_1
public import Erdos939.CT_0_1_2
public import Erdos939.CT_0_1_3
public import Erdos939.Dir_1
public import Erdos939.Dir_3
public import Erdos939.Mp_R_20
public import Erdos939.Mp_R_21
public import Erdos939.Mp_R_24
public import Erdos939.Mp_R_25
public import Erdos939.Mp_R_26
public import Erdos939.Mp_R_31
public import Erdos939.Mp_R_32
public import Erdos939.Mp_R_36
public import Erdos939.Mp_R_39
public import Erdos939.Mp_R_40
public import Erdos939.Mp_R_43
public import Erdos939.Mp_R_44
public import Erdos939.Mp_R_51
public import Erdos939.Mp_R_52
public import Erdos939.Mp_R_54
public import Erdos939.Mp_R_57
public import Erdos939.Mp_R_60
public import Erdos939.Mp_R_61

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_2_1_17 : NoCoprimeDiff (IsABand 0 2 16) bT_0_0_1.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_1 [rM_0_2_1_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_1_17_0) (by decide))
private theorem hP_0_2_1_33 : NoCoprimeDiff (IsABand 0 2 32) bT_0_0_1.values cT_0_1_33.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_1 [rM_0_2_1_33_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_1_33_0) (by decide))
private theorem hP_0_2_1_65 : NoCoprimeDiff (IsABand 0 2 64) bT_0_0_1.values cT_0_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_1 [rM_0_2_1_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_1_65_0) (by decide))
private theorem hP_0_2_1_97 : NoCoprimeDiff (IsABand 0 2 96) bT_0_0_1.values cT_0_1_97.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_1 [rM_0_2_1_97_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_1_97_0) (by decide))
private theorem hP_0_2_1_113 : NoCoprimeDiff (IsABand 0 2 112) bT_0_0_1.values cT_0_1_113.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_1 [rM_0_2_1_113_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_1_113_0) (by decide))
private theorem hP_0_2_1_177 : NoCoprimeDiff (IsABand 0 2 176) bT_0_0_1.values cT_0_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_1 [rM_0_2_1_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_1_177_0) (by decide))
private theorem hP_0_2_1_225 : NoCoprimeDiff (IsABand 0 2 224) bT_0_0_1.values cT_0_1_225.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_1 [rM_0_2_1_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_1_225_0) (by decide))
private theorem hP_0_2_49_17 : NoCoprimeDiff (IsABand 0 2 208) bT_0_0_49.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_49 [rM_0_2_49_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_49_17_0) (by decide))
private theorem hP_0_2_49_33 : NoCoprimeDiff (IsABand 0 2 224) bT_0_0_49.values cT_0_1_33.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_49 [rM_0_2_49_33_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_49_33_0) (by decide))
private theorem hP_0_2_49_65 : NoCoprimeDiff (IsABand 0 2 16) bT_0_0_49.values cT_0_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_49 [rM_0_2_49_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_49_65_0) (by decide))
private theorem hP_0_2_49_97 : NoCoprimeDiff (IsABand 0 2 48) bT_0_0_49.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_48 h) hDir_0_2_49_97
private theorem hP_0_2_49_113 : NoCoprimeDiff (IsABand 0 2 64) bT_0_0_49.values cT_0_1_113.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_49 [rM_0_2_49_113_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_49_113_0) (by decide))
private theorem hP_0_2_49_177 : NoCoprimeDiff (IsABand 0 2 128) bT_0_0_49.values cT_0_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_49 [rM_0_2_49_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_49_177_0) (by decide))
private theorem hP_0_2_49_225 : NoCoprimeDiff (IsABand 0 2 176) bT_0_0_49.values cT_0_1_225.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_49 [rM_0_2_49_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_49_225_0) (by decide))
private theorem hP_0_2_81_17 : NoCoprimeDiff (IsABand 0 2 176) bT_0_0_81.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_81 [rM_0_2_81_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_81_17_0) (by decide))
private theorem hP_0_2_81_65 : NoCoprimeDiff (IsABand 0 2 224) bT_0_0_81.values cT_0_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_81 [rM_0_2_81_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_81_65_0) (by decide))
private theorem hP_0_2_81_97 : NoCoprimeDiff (IsABand 0 2 16) bT_0_0_81.values cT_0_1_97.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_81 [rM_0_2_81_97_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_81_97_0) (by decide))
private theorem hP_0_2_81_113 : NoCoprimeDiff (IsABand 0 2 32) bT_0_0_81.values cT_0_1_113.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_81 [rM_0_2_81_113_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_81_113_0) (by decide))
private theorem hP_0_2_129_17 : NoCoprimeDiff (IsABand 0 2 128) bT_0_0_129.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_129 [rM_0_2_129_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_129_17_0) (by decide))
private theorem hP_0_2_129_65 : NoCoprimeDiff (IsABand 0 2 176) bT_0_0_129.values cT_0_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_129 [rM_0_2_129_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_129_65_0) (by decide))
private theorem hP_0_2_129_97 : NoCoprimeDiff (IsABand 0 2 208) bT_0_0_129.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_208 h) hDir_0_2_129_97
private theorem hP_0_2_129_113 : NoCoprimeDiff (IsABand 0 2 224) bT_0_0_129.values cT_0_1_113.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_129 [rM_0_2_129_113_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_129_113_0) (by decide))
private theorem hP_0_2_145_17 : NoCoprimeDiff (IsABand 0 2 112) bT_0_0_145.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_145 [rM_0_2_145_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_145_17_0) (by decide))
private theorem hP_0_2_145_33 : NoCoprimeDiff (IsABand 0 2 128) bT_0_0_145.values cT_0_1_33.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_145 [rM_0_2_145_33_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_145_33_0) (by decide))
private theorem hP_0_2_145_97 : NoCoprimeDiff (IsABand 0 2 192) bT_0_0_145.values cT_0_1_97.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_145 [rM_0_2_145_97_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_145_97_0) (by decide))
private theorem hP_0_2_145_113 : NoCoprimeDiff (IsABand 0 2 208) bT_0_0_145.values cT_0_1_113.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_145 [rM_0_2_145_113_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_145_113_0) (by decide))
private theorem hP_0_2_145_177 : NoCoprimeDiff (IsABand 0 2 32) bT_0_0_145.values cT_0_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_145 [rM_0_2_145_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_145_177_0) (by decide))
private theorem hP_0_2_225_17 : NoCoprimeDiff (IsABand 0 2 32) bT_0_0_225.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_225 [rM_0_2_225_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_225_17_0) (by decide))
private theorem hP_0_2_225_97 : NoCoprimeDiff (IsABand 0 2 112) bT_0_0_225.values cT_0_1_97.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_225 [rM_0_2_225_97_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_225_97_0) (by decide))
private theorem hP_0_2_225_113 : NoCoprimeDiff (IsABand 0 2 128) bT_0_0_225.values cT_0_1_113.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_225 [rM_0_2_225_113_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_225_113_0) (by decide))
def sbB_0_2_1 : Nat → List Nat
  | 1 => bT_0_0_1.values
  | 49 => bT_0_0_49.values
  | 81 => bT_0_0_81.values
  | 129 => bT_0_0_129.values
  | 145 => bT_0_0_145.values
  | 225 => bT_0_0_225.values
  | _ => []
def sbC_0_2_1 : Nat → List Nat
  | 17 => cT_0_1_17.values
  | 33 => cT_0_1_33.values
  | 65 => cT_0_1_65.values
  | 97 => cT_0_1_97.values
  | 113 => cT_0_1_113.values
  | 177 => cT_0_1_177.values
  | 225 => cT_0_1_225.values
  | _ => []
theorem hSB_0_2_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 0 2 (a % 240) a) (hb : b ∈ sbB_0_2_1 (b % 240)) (hc : c ∈ sbC_0_2_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 2) (B := sbB_0_2_1) (C := sbC_0_2_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_2_1
  split
  · unfold sbC_0_2_1
    split
    · exact hP_0_2_1_17
    · exact hP_0_2_1_33
    · exact hP_0_2_1_65
    · exact hP_0_2_1_97
    · exact hP_0_2_1_113
    · exact hP_0_2_1_177
    · exact hP_0_2_1_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_2_1
    split
    · exact hP_0_2_49_17
    · exact hP_0_2_49_33
    · exact hP_0_2_49_65
    · exact hP_0_2_49_97
    · exact hP_0_2_49_113
    · exact hP_0_2_49_177
    · exact hP_0_2_49_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_2_1
    split
    · exact hP_0_2_81_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_2_81_65
    · exact hP_0_2_81_97
    · exact hP_0_2_81_113
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_2_1
    split
    · exact hP_0_2_129_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_2_129_65
    · exact hP_0_2_129_97
    · exact hP_0_2_129_113
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_2_1
    split
    · exact hP_0_2_145_17
    · exact hP_0_2_145_33
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_2_145_97
    · exact hP_0_2_145_113
    · exact hP_0_2_145_177
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_2_1
    split
    · exact hP_0_2_225_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_2_225_97
    · exact hP_0_2_225_113
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
