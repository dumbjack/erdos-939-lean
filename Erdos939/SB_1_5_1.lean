module
public import Erdos939.ADefs
public import Erdos939.AOrbEq
public import Erdos939.AWrap_1_1
public import Erdos939.BT_1_0_0
public import Erdos939.BT_1_0_2
public import Erdos939.BT_1_0_3
public import Erdos939.BT_1_0_4
public import Erdos939.BT_1_0_5
public import Erdos939.BT_1_0_6
public import Erdos939.BmB_1_0_129
public import Erdos939.BmB_1_0_145
public import Erdos939.BmB_1_0_225
public import Erdos939.BmB_1_0_49
public import Erdos939.CT_1_3_0
public import Erdos939.Mp_R_169
public import Erdos939.Mp_R_175

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_1_5_1_17 : NoCoprimeDiff (IsABand 1 1 16) bT_1_0_1.values cT_1_3_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_5_1_177 : NoCoprimeDiff (IsABand 1 1 176) bT_1_0_1.values cT_1_3_177.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_5_49_17 : NoCoprimeDiff (IsABand 1 1 208) bT_1_0_49.values cT_1_3_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_5_49_177 : NoCoprimeDiff (IsABand 1 1 128) bT_1_0_49.values cT_1_3_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_1_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_49 [rM_1_5_49_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_5_49_177_0) (by decide))
private theorem hP_1_5_81_17 : NoCoprimeDiff (IsABand 1 1 176) bT_1_0_81.values cT_1_3_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_5_129_17 : NoCoprimeDiff (IsABand 1 1 128) bT_1_0_129.values cT_1_3_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_1_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_129 [rM_1_5_129_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_5_129_17_0) (by decide))
private theorem hP_1_5_145_17 : NoCoprimeDiff (IsABand 1 1 112) bT_1_0_145.values cT_1_3_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_5_145_177 : NoCoprimeDiff (IsABand 1 1 32) bT_1_0_145.values cT_1_3_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_1_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_145 [rM_1_5_145_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_5_145_177_0) (by decide))
private theorem hP_1_5_225_17 : NoCoprimeDiff (IsABand 1 1 32) bT_1_0_225.values cT_1_3_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_1_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_0_225 [rM_1_5_225_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_5_225_17_0) (by decide))
def sbB_1_5_1 : Nat → List Nat
  | 1 => bT_1_0_1.values
  | 49 => bT_1_0_49.values
  | 81 => bT_1_0_81.values
  | 129 => bT_1_0_129.values
  | 145 => bT_1_0_145.values
  | 225 => bT_1_0_225.values
  | _ => []
def sbC_1_5_1 : Nat → List Nat
  | 17 => cT_1_3_17.values
  | 177 => cT_1_3_177.values
  | _ => []
theorem hSB_1_5_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 1 1 (a % 240) a) (hb : b ∈ sbB_1_5_1 (b % 240)) (hc : c ∈ sbC_1_5_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 1) (B := sbB_1_5_1) (C := sbC_1_5_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_5_1
  split
  · unfold sbC_1_5_1
    split
    · exact hP_1_5_1_17
    · exact hP_1_5_1_177
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_5_1
    split
    · exact hP_1_5_49_17
    · exact hP_1_5_49_177
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_5_1
    split
    · exact hP_1_5_81_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_5_1
    split
    · exact hP_1_5_129_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_5_1
    split
    · exact hP_1_5_145_17
    · exact hP_1_5_145_177
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_5_1
    split
    · exact hP_1_5_225_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
