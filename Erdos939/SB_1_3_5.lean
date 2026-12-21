module
public import Erdos939.ADefs
public import Erdos939.AWrap_1_3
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
public import Erdos939.BmBP_77
public import Erdos939.BmBP_78
public import Erdos939.BmBP_80
public import Erdos939.BmBP_81
public import Erdos939.BmBP_84
public import Erdos939.BmBP_85
public import Erdos939.BmBP_88
public import Erdos939.BmBP_89
public import Erdos939.BmBP_92
public import Erdos939.BmB_1_1_5
public import Erdos939.BmCP_24
public import Erdos939.BmC_1_1_5
public import Erdos939.CT_1_1_0
public import Erdos939.Mp_F_245
public import Erdos939.Mp_F_252
public import Erdos939.Mp_F_253
public import Erdos939.Mp_F_259
public import Erdos939.Mp_F_262
public import Erdos939.Mp_F_263
public import Erdos939.Mp_F_272
public import Erdos939.Mp_F_275
public import Erdos939.Mp_F_276
public import Erdos939.Mp_F_283
public import Erdos939.Mp_F_284
public import Erdos939.Mp_F_289
public import Erdos939.Mp_F_297
public import Erdos939.Mp_F_298
public import Erdos939.Mp_F_299
public import Erdos939.Mp_F_304
public import Erdos939.Mp_F_309
public import Erdos939.Mp_F_310
public import Erdos939.Mp_F_317
public import Erdos939.Mp_F_318
public import Erdos939.Mp_F_319
public import Erdos939.Mp_F_320
public import Erdos939.Mp_R_247
public import Erdos939.Mp_R_258
public import Erdos939.Mp_R_267
public import Erdos939.Mp_R_271
public import Erdos939.Mp_R_279
public import Erdos939.Mp_R_285
public import Erdos939.Mp_R_287
public import Erdos939.Mp_R_294
public import Erdos939.Mp_R_301
public import Erdos939.Mp_R_312
public import Erdos939.Mp_R_322

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_1_3_5_21 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_5.values cT_1_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_5 [rM_1_3_5_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_5_21_0) (by decide))
private theorem hP_1_3_21_5 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_21.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_21_5_0,rM_1_3_21_5_1,rM_1_3_21_5_2] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_21_5_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_21_5_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_21_5_2) (fun hc => False.elim (List.not_mem_nil hc))))) (by decide))
private theorem hP_1_3_37_5 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_37.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_37_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_37_5_0) (by decide))
private theorem hP_1_3_37_21 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_37.values cT_1_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_37 [rM_1_3_37_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_37_21_0) (by decide))
private theorem hP_1_3_37_165 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_37.values cT_1_1_165.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_37 [rM_1_3_37_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_37_165_0) (by decide))
private theorem hP_1_3_53_5 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_53.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_53_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_53_5_0) (by decide))
private theorem hP_1_3_53_21 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_53.values cT_1_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_53 [rM_1_3_53_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_53_21_0) (by decide))
private theorem hP_1_3_53_165 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_53.values cT_1_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_165 [rM_1_3_53_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_53_165_0) (by decide))
private theorem hP_1_3_69_5 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_69.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_69_5_0,rM_1_3_69_5_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_69_5_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_69_5_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_85_21 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_85.values cT_1_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_85 [rM_1_3_85_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_85_21_0) (by decide))
private theorem hP_1_3_101_5 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_101.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_101_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_101_5_0) (by decide))
private theorem hP_1_3_101_21 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_101.values cT_1_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_101 [rM_1_3_101_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_101_21_0) (by decide))
private theorem hP_1_3_101_165 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_101.values cT_1_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_165 [rM_1_3_101_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_101_165_0) (by decide))
private theorem hP_1_3_117_5 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_117.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_117_5_0,rM_1_3_117_5_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_117_5_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_117_5_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_133_5 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_133.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_133_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_133_5_0) (by decide))
private theorem hP_1_3_133_21 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_133.values cT_1_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_133 [rM_1_3_133_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_133_21_0) (by decide))
private theorem hP_1_3_133_165 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_133.values cT_1_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_165 [rM_1_3_133_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_133_165_0) (by decide))
private theorem hP_1_3_149_5 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_149.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_149_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_149_5_0) (by decide))
private theorem hP_1_3_149_21 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_149.values cT_1_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_149 [rM_1_3_149_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_149_21_0) (by decide))
private theorem hP_1_3_149_165 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_149.values cT_1_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_165 [rM_1_3_149_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_149_165_0) (by decide))
private theorem hP_1_3_181_5 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_181.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_181_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_181_5_0) (by decide))
private theorem hP_1_3_181_21 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_181.values cT_1_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_181 [rM_1_3_181_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_181_21_0) (by decide))
private theorem hP_1_3_181_165 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_181.values cT_1_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_165 [rM_1_3_181_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_181_165_0) (by decide))
private theorem hP_1_3_197_5 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_197.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_197_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_197_5_0) (by decide))
private theorem hP_1_3_197_21 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_197.values cT_1_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_197 [rM_1_3_197_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_197_21_0) (by decide))
private theorem hP_1_3_197_165 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_197.values cT_1_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_165 [rM_1_3_197_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_197_165_0) (by decide))
private theorem hP_1_3_213_5 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_213.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_213_5_0,rM_1_3_213_5_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_213_5_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_213_5_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_229_5 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_229.values cT_1_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_5 [rM_1_3_229_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_229_5_0) (by decide))
private theorem hP_1_3_229_21 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_229.values cT_1_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_229 [rM_1_3_229_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_229_21_0) (by decide))
private theorem hP_1_3_229_165 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_229.values cT_1_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_165 [rM_1_3_229_165_0,rM_1_3_229_165_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_229_165_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_229_165_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
def sbB_1_3_5 : Nat → List Nat
  | 5 => bT_1_1_5.values
  | 21 => bT_1_1_21.values
  | 37 => bT_1_1_37.values
  | 53 => bT_1_1_53.values
  | 69 => bT_1_1_69.values
  | 85 => bT_1_1_85.values
  | 101 => bT_1_1_101.values
  | 117 => bT_1_1_117.values
  | 133 => bT_1_1_133.values
  | 149 => bT_1_1_149.values
  | 165 => bT_1_1_165.values
  | 181 => bT_1_1_181.values
  | 197 => bT_1_1_197.values
  | 213 => bT_1_1_213.values
  | 229 => bT_1_1_229.values
  | _ => []
def sbC_1_3_5 : Nat → List Nat
  | 5 => cT_1_1_5.values
  | 21 => cT_1_1_21.values
  | 165 => cT_1_1_165.values
  | _ => []
theorem hSB_1_3_5 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 5) (hc16 : c % 16 = 5) (hA : IsABand 1 3 (a % 240) a) (hb : b ∈ sbB_1_3_5 (b % 240)) (hc : c ∈ sbC_1_3_5 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 3) (B := sbB_1_3_5) (C := sbC_1_3_5) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_3_5
  split
  · unfold sbC_1_3_5
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_5_21
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_21_5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_37_5
    · exact hP_1_3_37_21
    · exact hP_1_3_37_165
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_53_5
    · exact hP_1_3_53_21
    · exact hP_1_3_53_165
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_69_5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_85_21
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_101_5
    · exact hP_1_3_101_21
    · exact hP_1_3_101_165
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_117_5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_133_5
    · exact hP_1_3_133_21
    · exact hP_1_3_133_165
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_149_5
    · exact hP_1_3_149_21
    · exact hP_1_3_149_165
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_181_5
    · exact hP_1_3_181_21
    · exact hP_1_3_181_165
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_197_5
    · exact hP_1_3_197_21
    · exact hP_1_3_197_165
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_213_5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_5
    split
    · exact hP_1_3_229_5
    · exact hP_1_3_229_21
    · exact hP_1_3_229_165
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
