module
public import Erdos939.ADefs
public import Erdos939.AWrap_1_2
public import Erdos939.BT_1_0_0
public import Erdos939.BT_1_0_2
public import Erdos939.BT_1_0_3
public import Erdos939.BT_1_0_4
public import Erdos939.BT_1_0_5
public import Erdos939.BT_1_0_6
public import Erdos939.BmB_1_0_1
public import Erdos939.BmB_1_0_129
public import Erdos939.BmB_1_0_145
public import Erdos939.BmB_1_0_225
public import Erdos939.BmB_1_0_49
public import Erdos939.BmB_1_0_81
public import Erdos939.CT_1_1_0
public import Erdos939.CT_1_1_1
public import Erdos939.Mp_R_186
public import Erdos939.Mp_R_189
public import Erdos939.Mp_R_197
public import Erdos939.Mp_R_208
public import Erdos939.Mp_R_212
public import Erdos939.Mp_R_223
public import Erdos939.Mp_R_224
public import Erdos939.Mp_R_234
public import Erdos939.Mp_R_239

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_1_2_1_17 : NoCoprimeDiff (IsABand 1 2 16) bT_1_0_1.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_1 [rM_1_2_1_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_1_17_0) (by decide))
private theorem hP_1_2_1_65 : NoCoprimeDiff (IsABand 1 2 64) bT_1_0_1.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_1 [rM_1_2_1_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_1_65_0) (by decide))
private theorem hP_1_2_1_177 : NoCoprimeDiff (IsABand 1 2 176) bT_1_0_1.values cT_1_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_1 [rM_1_2_1_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_1_177_0) (by decide))
private theorem hP_1_2_1_225 : NoCoprimeDiff (IsABand 1 2 224) bT_1_0_1.values cT_1_1_225.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_1 [rM_1_2_1_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_1_225_0) (by decide))
private theorem hP_1_2_49_17 : NoCoprimeDiff (IsABand 1 2 208) bT_1_0_49.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_49 [rM_1_2_49_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_49_17_0) (by decide))
private theorem hP_1_2_49_65 : NoCoprimeDiff (IsABand 1 2 16) bT_1_0_49.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_49 [rM_1_2_49_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_49_65_0) (by decide))
private theorem hP_1_2_49_177 : NoCoprimeDiff (IsABand 1 2 128) bT_1_0_49.values cT_1_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_49 [rM_1_2_49_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_49_177_0) (by decide))
private theorem hP_1_2_49_225 : NoCoprimeDiff (IsABand 1 2 176) bT_1_0_49.values cT_1_1_225.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_49 [rM_1_2_49_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_49_225_0) (by decide))
private theorem hP_1_2_81_17 : NoCoprimeDiff (IsABand 1 2 176) bT_1_0_81.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_81 [rM_1_2_81_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_81_17_0) (by decide))
private theorem hP_1_2_81_65 : NoCoprimeDiff (IsABand 1 2 224) bT_1_0_81.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_81 [rM_1_2_81_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_81_65_0) (by decide))
private theorem hP_1_2_129_17 : NoCoprimeDiff (IsABand 1 2 128) bT_1_0_129.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_129 [rM_1_2_129_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_129_17_0) (by decide))
private theorem hP_1_2_129_65 : NoCoprimeDiff (IsABand 1 2 176) bT_1_0_129.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_129 [rM_1_2_129_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_129_65_0) (by decide))
private theorem hP_1_2_145_17 : NoCoprimeDiff (IsABand 1 2 112) bT_1_0_145.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_145 [rM_1_2_145_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_145_17_0) (by decide))
private theorem hP_1_2_145_177 : NoCoprimeDiff (IsABand 1 2 32) bT_1_0_145.values cT_1_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_145 [rM_1_2_145_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_145_177_0) (by decide))
private theorem hP_1_2_225_17 : NoCoprimeDiff (IsABand 1 2 32) bT_1_0_225.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_225 [rM_1_2_225_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_2_225_17_0) (by decide))
def sbB_1_2_1 : Nat → List Nat
  | 1 => bT_1_0_1.values
  | 49 => bT_1_0_49.values
  | 81 => bT_1_0_81.values
  | 129 => bT_1_0_129.values
  | 145 => bT_1_0_145.values
  | 225 => bT_1_0_225.values
  | _ => []
def sbC_1_2_1 : Nat → List Nat
  | 17 => cT_1_1_17.values
  | 65 => cT_1_1_65.values
  | 177 => cT_1_1_177.values
  | 225 => cT_1_1_225.values
  | _ => []
theorem hSB_1_2_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 1 2 (a % 240) a) (hb : b ∈ sbB_1_2_1 (b % 240)) (hc : c ∈ sbC_1_2_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 2) (B := sbB_1_2_1) (C := sbC_1_2_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_2_1
  split
  · unfold sbC_1_2_1
    split
    · exact hP_1_2_1_17
    · exact hP_1_2_1_65
    · exact hP_1_2_1_177
    · exact hP_1_2_1_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_2_1
    split
    · exact hP_1_2_49_17
    · exact hP_1_2_49_65
    · exact hP_1_2_49_177
    · exact hP_1_2_49_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_2_1
    split
    · exact hP_1_2_81_17
    · exact hP_1_2_81_65
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_2_1
    split
    · exact hP_1_2_129_17
    · exact hP_1_2_129_65
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_2_1
    split
    · exact hP_1_2_145_17
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_2_145_177
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_2_1
    split
    · exact hP_1_2_225_17
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
