module
public import Erdos939.ADefs
public import Erdos939.AWrap_1_3
public import Erdos939.BT_1_1_10
public import Erdos939.BT_1_1_11
public import Erdos939.BT_1_1_12
public import Erdos939.BT_1_1_13
public import Erdos939.BT_1_1_14
public import Erdos939.BT_1_1_15
public import Erdos939.BT_1_1_3
public import Erdos939.BT_1_1_5
public import Erdos939.BT_1_1_6
public import Erdos939.BT_1_1_7
public import Erdos939.BT_1_1_8
public import Erdos939.BT_1_1_9
public import Erdos939.BmBP_76
public import Erdos939.BmBP_77
public import Erdos939.BmBP_80
public import Erdos939.BmBP_83
public import Erdos939.BmBP_85
public import Erdos939.BmBP_88
public import Erdos939.BmBP_91
public import Erdos939.BmCP_23
public import Erdos939.CT_1_1_0
public import Erdos939.Mp_F_246
public import Erdos939.Mp_R_257
public import Erdos939.Mp_R_266
public import Erdos939.Mp_R_279
public import Erdos939.Mp_R_287
public import Erdos939.Mp_R_301
public import Erdos939.Mp_R_312
public import Erdos939.Mp_R_321

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_1_3_31_15 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_31.values cT_1_1_15.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_31 [rM_1_3_31_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_31_15_0) (by decide))
private theorem hP_1_3_47_15 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_47.values cT_1_1_15.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_47 [rM_1_3_47_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_47_15_0) (by decide))
private theorem hP_1_3_79_15 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_79.values cT_1_1_15.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_79 [rM_1_3_79_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_79_15_0) (by decide))
private theorem hP_1_3_127_15 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_127.values cT_1_1_15.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_127 [rM_1_3_127_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_127_15_0) (by decide))
private theorem hP_1_3_143_15 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_143.values cT_1_1_15.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_143 [rM_1_3_143_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_143_15_0) (by decide))
private theorem hP_1_3_191_15 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_191.values cT_1_1_15.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_191 [rM_1_3_191_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_191_15_0) (by decide))
private theorem hP_1_3_223_15 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_223.values cT_1_1_15.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_223 [rM_1_3_223_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_223_15_0) (by decide))
private theorem hP_1_3_239_15 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_239.values cT_1_1_15.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_15 [rM_1_3_239_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_239_15_0) (by decide))
def sbB_1_3_15 : Nat → List Nat
  | 15 => bT_1_1_15.values
  | 31 => bT_1_1_31.values
  | 47 => bT_1_1_47.values
  | 63 => bT_1_1_63.values
  | 79 => bT_1_1_79.values
  | 95 => bT_1_1_95.values
  | 111 => bT_1_1_111.values
  | 127 => bT_1_1_127.values
  | 143 => bT_1_1_143.values
  | 159 => bT_1_1_159.values
  | 175 => bT_1_1_175.values
  | 191 => bT_1_1_191.values
  | 207 => bT_1_1_207.values
  | 223 => bT_1_1_223.values
  | 239 => bT_1_1_239.values
  | _ => []
def sbC_1_3_15 : Nat → List Nat
  | 15 => cT_1_1_15.values
  | _ => []
theorem hSB_1_3_15 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 15) (hc16 : c % 16 = 15) (hA : IsABand 1 3 (a % 240) a) (hb : b ∈ sbB_1_3_15 (b % 240)) (hc : c ∈ sbC_1_3_15 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 3) (B := sbB_1_3_15) (C := sbC_1_3_15) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_3_15
  split
  · unfold sbC_1_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact hP_1_3_31_15
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact hP_1_3_47_15
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact hP_1_3_79_15
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact hP_1_3_127_15
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact hP_1_3_143_15
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact hP_1_3_191_15
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact hP_1_3_223_15
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_15
    split
    · exact hP_1_3_239_15
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
