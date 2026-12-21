module
public import Erdos939.ADefs
public import Erdos939.AWrap_0_2
public import Erdos939.BT_0_0_1
public import Erdos939.BT_0_0_2
public import Erdos939.BmBP_52
public import Erdos939.BmBP_53
public import Erdos939.BmB_0_0_105
public import Erdos939.BmB_0_0_25
public import Erdos939.BmB_0_0_9
public import Erdos939.CT_0_1_0
public import Erdos939.CT_0_1_1
public import Erdos939.CT_0_1_2
public import Erdos939.CT_0_1_3
public import Erdos939.Dir_1
public import Erdos939.Dir_2
public import Erdos939.Dir_3
public import Erdos939.Mp_R_21
public import Erdos939.Mp_R_24
public import Erdos939.Mp_R_25
public import Erdos939.Mp_R_26
public import Erdos939.Mp_R_28
public import Erdos939.Mp_R_32
public import Erdos939.Mp_R_34
public import Erdos939.Mp_R_39
public import Erdos939.Mp_R_40
public import Erdos939.Mp_R_43
public import Erdos939.Mp_R_44
public import Erdos939.Mp_R_46
public import Erdos939.Mp_R_48
public import Erdos939.Mp_R_51
public import Erdos939.Mp_R_52
public import Erdos939.Mp_R_54
public import Erdos939.Mp_R_57
public import Erdos939.Mp_R_61

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_2_9_25 : NoCoprimeDiff (IsABand 0 2 16) bT_0_0_9.values cT_0_1_25.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_9 [rM_0_2_9_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_9_25_0) (by decide))
private theorem hP_0_2_9_41 : NoCoprimeDiff (IsABand 0 2 32) bT_0_0_9.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_9 [rM_0_2_9_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_9_41_0) (by decide))
private theorem hP_0_2_9_73 : NoCoprimeDiff (IsABand 0 2 64) bT_0_0_9.values cT_0_1_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_9 [rM_0_2_9_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_9_73_0) (by decide))
private theorem hP_0_2_9_89 : NoCoprimeDiff (IsABand 0 2 80) bT_0_0_9.values cT_0_1_89.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_9 [rM_0_2_9_89_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_9_89_0) (by decide))
private theorem hP_0_2_9_137 : NoCoprimeDiff (IsABand 0 2 128) bT_0_0_9.values cT_0_1_137.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_9 [rM_0_2_9_137_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_9_137_0) (by decide))
private theorem hP_0_2_9_185 : NoCoprimeDiff (IsABand 0 2 176) bT_0_0_9.values cT_0_1_185.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_9 [rM_0_2_9_185_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_9_185_0) (by decide))
private theorem hP_0_2_25_41 : NoCoprimeDiff (IsABand 0 2 16) bT_0_0_25.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_2_25_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_25_41_0) (by decide))
private theorem hP_0_2_25_57 : NoCoprimeDiff (IsABand 0 2 32) bT_0_0_25.values cT_0_1_57.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_2_25_57_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_25_57_0) (by decide))
private theorem hP_0_2_25_73 : NoCoprimeDiff (IsABand 0 2 48) bT_0_0_25.values cT_0_1_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_2_25_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_25_73_0) (by decide))
private theorem hP_0_2_25_89 : NoCoprimeDiff (IsABand 0 2 64) bT_0_0_25.values cT_0_1_89.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_2_25_89_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_25_89_0) (by decide))
private theorem hP_0_2_25_137 : NoCoprimeDiff (IsABand 0 2 112) bT_0_0_25.values cT_0_1_137.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_2_25_137_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_25_137_0) (by decide))
private theorem hP_0_2_25_153 : NoCoprimeDiff (IsABand 0 2 128) bT_0_0_25.values cT_0_1_153.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_2_25_153_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_25_153_0) (by decide))
private theorem hP_0_2_25_201 : NoCoprimeDiff (IsABand 0 2 176) bT_0_0_25.values cT_0_1_201.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_2_25_201_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_25_201_0) (by decide))
private theorem hP_0_2_105_41 : NoCoprimeDiff (IsABand 0 2 176) bT_0_0_105.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_105 [rM_0_2_105_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_105_41_0) (by decide))
private theorem hP_0_2_105_73 : NoCoprimeDiff (IsABand 0 2 208) bT_0_0_105.values cT_0_1_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_105 [rM_0_2_105_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_105_73_0) (by decide))
private theorem hP_0_2_105_89 : NoCoprimeDiff (IsABand 0 2 224) bT_0_0_105.values cT_0_1_89.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_105 [rM_0_2_105_89_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_105_89_0) (by decide))
private theorem hP_0_2_105_137 : NoCoprimeDiff (IsABand 0 2 32) bT_0_0_105.values cT_0_1_137.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_105 [rM_0_2_105_137_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_105_137_0) (by decide))
private theorem hP_0_2_121_25 : NoCoprimeDiff (IsABand 0 2 144) bT_0_0_121.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_144 h) hDir_0_2_121_25
private theorem hP_0_2_121_41 : NoCoprimeDiff (IsABand 0 2 160) bT_0_0_121.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_121 [rM_0_2_121_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_121_41_0) (by decide))
private theorem hP_0_2_121_57 : NoCoprimeDiff (IsABand 0 2 176) bT_0_0_121.values cT_0_1_57.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_121 [rM_0_2_121_57_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_121_57_0) (by decide))
private theorem hP_0_2_121_73 : NoCoprimeDiff (IsABand 0 2 192) bT_0_0_121.values cT_0_1_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_121 [rM_0_2_121_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_121_73_0) (by decide))
private theorem hP_0_2_121_89 : NoCoprimeDiff (IsABand 0 2 208) bT_0_0_121.values cT_0_1_89.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_121 [rM_0_2_121_89_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_121_89_0) (by decide))
private theorem hP_0_2_121_105 : NoCoprimeDiff (IsABand 0 2 224) bT_0_0_121.values cT_0_1_105.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_121 [rM_0_2_121_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_121_105_0) (by decide))
private theorem hP_0_2_121_137 : NoCoprimeDiff (IsABand 0 2 16) bT_0_0_121.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_16 h) hDir_0_2_121_137
private theorem hP_0_2_121_153 : NoCoprimeDiff (IsABand 0 2 32) bT_0_0_121.values cT_0_1_153.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_121 [rM_0_2_121_153_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_121_153_0) (by decide))
private theorem hP_0_2_121_185 : NoCoprimeDiff (IsABand 0 2 64) bT_0_0_121.values cT_0_1_185.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_121 [rM_0_2_121_185_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_121_185_0) (by decide))
private theorem hP_0_2_121_201 : NoCoprimeDiff (IsABand 0 2 80) bT_0_0_121.values cT_0_1_201.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_121 [rM_0_2_121_201_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_121_201_0) (by decide))
private theorem hP_0_2_169_25 : NoCoprimeDiff (IsABand 0 2 96) bT_0_0_169.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_96 h) hDir_0_2_169_25
private theorem hP_0_2_169_41 : NoCoprimeDiff (IsABand 0 2 112) bT_0_0_169.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_169 [rM_0_2_169_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_169_41_0) (by decide))
private theorem hP_0_2_169_57 : NoCoprimeDiff (IsABand 0 2 128) bT_0_0_169.values cT_0_1_57.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_169 [rM_0_2_169_57_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_169_57_0) (by decide))
private theorem hP_0_2_169_73 : NoCoprimeDiff (IsABand 0 2 144) bT_0_0_169.values cT_0_1_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_169 [rM_0_2_169_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_169_73_0) (by decide))
private theorem hP_0_2_169_89 : NoCoprimeDiff (IsABand 0 2 160) bT_0_0_169.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_160 h) hDir_0_2_169_89
private theorem hP_0_2_169_105 : NoCoprimeDiff (IsABand 0 2 176) bT_0_0_169.values cT_0_1_105.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_169 [rM_0_2_169_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_169_105_0) (by decide))
private theorem hP_0_2_169_137 : NoCoprimeDiff (IsABand 0 2 208) bT_0_0_169.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_208 h) hDir_0_2_169_137
private theorem hP_0_2_169_153 : NoCoprimeDiff (IsABand 0 2 224) bT_0_0_169.values cT_0_1_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_224 h) hDir_0_2_169_153
private theorem hP_0_2_169_185 : NoCoprimeDiff (IsABand 0 2 16) bT_0_0_169.values cT_0_1_185.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_169 [rM_0_2_169_185_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_169_185_0) (by decide))
private theorem hP_0_2_169_201 : NoCoprimeDiff (IsABand 0 2 32) bT_0_0_169.values cT_0_1_201.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_169 [rM_0_2_169_201_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_169_201_0) (by decide))
private theorem hP_0_2_201_25 : NoCoprimeDiff (IsABand 0 2 64) bT_0_0_201.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_64 h) hDir_0_2_201_25
private theorem hP_0_2_201_41 : NoCoprimeDiff (IsABand 0 2 80) bT_0_0_201.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_201 [rM_0_2_201_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_201_41_0) (by decide))
private theorem hP_0_2_201_73 : NoCoprimeDiff (IsABand 0 2 112) bT_0_0_201.values cT_0_1_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_201 [rM_0_2_201_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_201_73_0) (by decide))
private theorem hP_0_2_201_89 : NoCoprimeDiff (IsABand 0 2 128) bT_0_0_201.values cT_0_1_89.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_201 [rM_0_2_201_89_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_201_89_0) (by decide))
private theorem hP_0_2_201_137 : NoCoprimeDiff (IsABand 0 2 176) bT_0_0_201.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_176 h) hDir_0_2_201_137
private theorem hP_0_2_201_185 : NoCoprimeDiff (IsABand 0 2 224) bT_0_0_201.values cT_0_1_185.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_201 [rM_0_2_201_185_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_2_201_185_0) (by decide))
def sbB_0_2_9 : Nat → List Nat
  | 9 => bT_0_0_9.values
  | 25 => bT_0_0_25.values
  | 105 => bT_0_0_105.values
  | 121 => bT_0_0_121.values
  | 169 => bT_0_0_169.values
  | 201 => bT_0_0_201.values
  | _ => []
def sbC_0_2_9 : Nat → List Nat
  | 25 => cT_0_1_25.values
  | 41 => cT_0_1_41.values
  | 57 => cT_0_1_57.values
  | 73 => cT_0_1_73.values
  | 89 => cT_0_1_89.values
  | 105 => cT_0_1_105.values
  | 137 => cT_0_1_137.values
  | 153 => cT_0_1_153.values
  | 185 => cT_0_1_185.values
  | 201 => cT_0_1_201.values
  | _ => []
theorem hSB_0_2_9 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 9) (hc16 : c % 16 = 9) (hA : IsABand 0 2 (a % 240) a) (hb : b ∈ sbB_0_2_9 (b % 240)) (hc : c ∈ sbC_0_2_9 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 2) (B := sbB_0_2_9) (C := sbC_0_2_9) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_2_9
  split
  · unfold sbC_0_2_9
    split
    · exact hP_0_2_9_25
    · exact hP_0_2_9_41
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_2_9_73
    · exact hP_0_2_9_89
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_2_9_137
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_2_9_185
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_2_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_2_25_41
    · exact hP_0_2_25_57
    · exact hP_0_2_25_73
    · exact hP_0_2_25_89
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_2_25_137
    · exact hP_0_2_25_153
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_2_25_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_2_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_2_105_41
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_2_105_73
    · exact hP_0_2_105_89
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_2_105_137
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_2_9
    split
    · exact hP_0_2_121_25
    · exact hP_0_2_121_41
    · exact hP_0_2_121_57
    · exact hP_0_2_121_73
    · exact hP_0_2_121_89
    · exact hP_0_2_121_105
    · exact hP_0_2_121_137
    · exact hP_0_2_121_153
    · exact hP_0_2_121_185
    · exact hP_0_2_121_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_2_9
    split
    · exact hP_0_2_169_25
    · exact hP_0_2_169_41
    · exact hP_0_2_169_57
    · exact hP_0_2_169_73
    · exact hP_0_2_169_89
    · exact hP_0_2_169_105
    · exact hP_0_2_169_137
    · exact hP_0_2_169_153
    · exact hP_0_2_169_185
    · exact hP_0_2_169_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_2_9
    split
    · exact hP_0_2_201_25
    · exact hP_0_2_201_41
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_2_201_73
    · exact hP_0_2_201_89
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_2_201_137
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_2_201_185
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
