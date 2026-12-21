module
public import Erdos939.ADefs
public import Erdos939.AWrap_1_2
public import Erdos939.BT_1_1_10
public import Erdos939.BT_1_1_11
public import Erdos939.BT_1_1_12
public import Erdos939.BT_1_1_13
public import Erdos939.BT_1_1_14
public import Erdos939.BT_1_1_2
public import Erdos939.BT_1_1_4
public import Erdos939.BT_1_1_5
public import Erdos939.BT_1_1_6
public import Erdos939.BT_1_1_7
public import Erdos939.BT_1_1_8
public import Erdos939.BT_1_1_9
public import Erdos939.BmBP_75
public import Erdos939.BmBP_77
public import Erdos939.BmBP_79
public import Erdos939.BmBP_81
public import Erdos939.BmBP_84
public import Erdos939.BmBP_86
public import Erdos939.BmBP_87
public import Erdos939.BmBP_89
public import Erdos939.BmBP_91
public import Erdos939.BmBP_92
public import Erdos939.BmB_1_1_57
public import Erdos939.BmCP_22
public import Erdos939.BmC_1_0_9
public import Erdos939.CT_1_0_1
public import Erdos939.Mp_F_181
public import Erdos939.Mp_F_182
public import Erdos939.Mp_F_185
public import Erdos939.Mp_F_187
public import Erdos939.Mp_F_188
public import Erdos939.Mp_F_195
public import Erdos939.Mp_F_196
public import Erdos939.Mp_F_199
public import Erdos939.Mp_F_207
public import Erdos939.Mp_F_210
public import Erdos939.Mp_F_211
public import Erdos939.Mp_F_214
public import Erdos939.Mp_F_217
public import Erdos939.Mp_F_221
public import Erdos939.Mp_F_231
public import Erdos939.Mp_F_232
public import Erdos939.Mp_F_237
public import Erdos939.Mp_R_186
public import Erdos939.Mp_R_189
public import Erdos939.Mp_R_192
public import Erdos939.Mp_R_197
public import Erdos939.Mp_R_204
public import Erdos939.Mp_R_208
public import Erdos939.Mp_R_212
public import Erdos939.Mp_R_223
public import Erdos939.Mp_R_226
public import Erdos939.Mp_R_234
public import Erdos939.Mp_R_239

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_1_1_9_25 : NoCoprimeDiff (IsABand 1 2 16) bT_1_1_9.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_9 [rM_1_1_9_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_9_25_0) (by decide))
private theorem hP_1_1_25_9 : NoCoprimeDiff (IsABand 1 2 224) bT_1_1_25.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_1_25_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_25_9_0) (by decide))
private theorem hP_1_1_41_9 : NoCoprimeDiff (IsABand 1 2 208) bT_1_1_41.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_1_41_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_41_9_0) (by decide))
private theorem hP_1_1_41_25 : NoCoprimeDiff (IsABand 1 2 224) bT_1_1_41.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_41 [rM_1_1_41_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_41_25_0) (by decide))
private theorem hP_1_1_41_105 : NoCoprimeDiff (IsABand 1 2 64) bT_1_1_41.values cT_1_0_105.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_41 [rM_1_1_41_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_41_105_0) (by decide))
private theorem hP_1_1_57_25 : NoCoprimeDiff (IsABand 1 2 208) bT_1_1_57.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_57 [rM_1_1_57_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_57_25_0) (by decide))
private theorem hP_1_1_73_9 : NoCoprimeDiff (IsABand 1 2 176) bT_1_1_73.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_1_73_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_73_9_0) (by decide))
private theorem hP_1_1_73_25 : NoCoprimeDiff (IsABand 1 2 192) bT_1_1_73.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_73 [rM_1_1_73_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_73_25_0) (by decide))
private theorem hP_1_1_73_105 : NoCoprimeDiff (IsABand 1 2 32) bT_1_1_73.values cT_1_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_105 [rM_1_1_73_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_73_105_0) (by decide))
private theorem hP_1_1_89_9 : NoCoprimeDiff (IsABand 1 2 160) bT_1_1_89.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_1_89_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_89_9_0) (by decide))
private theorem hP_1_1_89_25 : NoCoprimeDiff (IsABand 1 2 176) bT_1_1_89.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_89 [rM_1_1_89_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_89_25_0) (by decide))
private theorem hP_1_1_89_105 : NoCoprimeDiff (IsABand 1 2 16) bT_1_1_89.values cT_1_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_105 [rM_1_1_89_105_0,rM_1_1_89_105_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_89_105_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_89_105_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_121_9 : NoCoprimeDiff (IsABand 1 2 128) bT_1_1_121.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_1_121_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_121_9_0) (by decide))
private theorem hP_1_1_121_25 : NoCoprimeDiff (IsABand 1 2 144) bT_1_1_121.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_25 [rM_1_1_121_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_121_25_0) (by decide))
private theorem hP_1_1_121_105 : NoCoprimeDiff (IsABand 1 2 224) bT_1_1_121.values cT_1_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_105 [rM_1_1_121_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_121_105_0) (by decide))
private theorem hP_1_1_137_9 : NoCoprimeDiff (IsABand 1 2 112) bT_1_1_137.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_1_137_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_137_9_0) (by decide))
private theorem hP_1_1_137_25 : NoCoprimeDiff (IsABand 1 2 128) bT_1_1_137.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_137 [rM_1_1_137_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_137_25_0) (by decide))
private theorem hP_1_1_137_105 : NoCoprimeDiff (IsABand 1 2 208) bT_1_1_137.values cT_1_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_105 [rM_1_1_137_105_0,rM_1_1_137_105_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_137_105_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_137_105_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_153_25 : NoCoprimeDiff (IsABand 1 2 112) bT_1_1_153.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_153 [rM_1_1_153_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_153_25_0) (by decide))
private theorem hP_1_1_169_9 : NoCoprimeDiff (IsABand 1 2 80) bT_1_1_169.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_1_169_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_169_9_0) (by decide))
private theorem hP_1_1_169_25 : NoCoprimeDiff (IsABand 1 2 96) bT_1_1_169.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_169 [rM_1_1_169_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_169_25_0) (by decide))
private theorem hP_1_1_169_105 : NoCoprimeDiff (IsABand 1 2 176) bT_1_1_169.values cT_1_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_105 [rM_1_1_169_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_169_105_0) (by decide))
private theorem hP_1_1_185_9 : NoCoprimeDiff (IsABand 1 2 64) bT_1_1_185.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_1_185_9_0,rM_1_1_185_9_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_185_9_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_185_9_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_201_25 : NoCoprimeDiff (IsABand 1 2 64) bT_1_1_201.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_201 [rM_1_1_201_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_201_25_0) (by decide))
private theorem hP_1_1_217_9 : NoCoprimeDiff (IsABand 1 2 32) bT_1_1_217.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_1_217_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_217_9_0) (by decide))
private theorem hP_1_1_217_25 : NoCoprimeDiff (IsABand 1 2 48) bT_1_1_217.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_217 [rM_1_1_217_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_217_25_0) (by decide))
private theorem hP_1_1_217_105 : NoCoprimeDiff (IsABand 1 2 128) bT_1_1_217.values cT_1_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_105 [rM_1_1_217_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_217_105_0) (by decide))
private theorem hP_1_1_233_9 : NoCoprimeDiff (IsABand 1 2 16) bT_1_1_233.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_1_233_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_233_9_0) (by decide))
private theorem hP_1_1_233_25 : NoCoprimeDiff (IsABand 1 2 32) bT_1_1_233.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_233 [rM_1_1_233_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_233_25_0) (by decide))
private theorem hP_1_1_233_105 : NoCoprimeDiff (IsABand 1 2 112) bT_1_1_233.values cT_1_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_105 [rM_1_1_233_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_233_105_0) (by decide))
def sbB_1_1_9 : Nat → List Nat
  | 9 => bT_1_1_9.values
  | 25 => bT_1_1_25.values
  | 41 => bT_1_1_41.values
  | 57 => bT_1_1_57.values
  | 73 => bT_1_1_73.values
  | 89 => bT_1_1_89.values
  | 105 => bT_1_1_105.values
  | 121 => bT_1_1_121.values
  | 137 => bT_1_1_137.values
  | 153 => bT_1_1_153.values
  | 169 => bT_1_1_169.values
  | 185 => bT_1_1_185.values
  | 201 => bT_1_1_201.values
  | 217 => bT_1_1_217.values
  | 233 => bT_1_1_233.values
  | _ => []
def sbC_1_1_9 : Nat → List Nat
  | 9 => cT_1_0_9.values
  | 25 => cT_1_0_25.values
  | 105 => cT_1_0_105.values
  | _ => []
theorem hSB_1_1_9 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 9) (hc16 : c % 16 = 9) (hA : IsABand 1 2 (a % 240) a) (hb : b ∈ sbB_1_1_9 (b % 240)) (hc : c ∈ sbC_1_1_9 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 2) (B := sbB_1_1_9) (C := sbC_1_1_9) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_1_9
  split
  · unfold sbC_1_1_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_1_9_25
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact hP_1_1_25_9
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact hP_1_1_41_9
    · exact hP_1_1_41_25
    · exact hP_1_1_41_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_1_57_25
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact hP_1_1_73_9
    · exact hP_1_1_73_25
    · exact hP_1_1_73_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact hP_1_1_89_9
    · exact hP_1_1_89_25
    · exact hP_1_1_89_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact hP_1_1_121_9
    · exact hP_1_1_121_25
    · exact hP_1_1_121_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact hP_1_1_137_9
    · exact hP_1_1_137_25
    · exact hP_1_1_137_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_1_153_25
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact hP_1_1_169_9
    · exact hP_1_1_169_25
    · exact hP_1_1_169_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact hP_1_1_185_9
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_1_201_25
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact hP_1_1_217_9
    · exact hP_1_1_217_25
    · exact hP_1_1_217_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_9
    split
    · exact hP_1_1_233_9
    · exact hP_1_1_233_25
    · exact hP_1_1_233_105
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
