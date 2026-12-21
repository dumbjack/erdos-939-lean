module
public import Erdos939.ADefs
public import Erdos939.AOrbEq
public import Erdos939.AWrap_0_1
public import Erdos939.BT_0_0_0
public import Erdos939.BT_0_0_1
public import Erdos939.BT_0_0_2
public import Erdos939.BmBP_52
public import Erdos939.BmB_0_0_1
public import Erdos939.BmB_0_0_145
public import Erdos939.BmB_0_0_225
public import Erdos939.BmB_0_0_81
public import Erdos939.CT_0_3_0
public import Erdos939.Mp_R_15
public import Erdos939.Mp_R_7
public import Erdos939.Mp_R_8

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_5_1_17 : NoCoprimeDiff (IsABand 0 1 16) bT_0_0_1.values cT_0_3_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_1_33 : NoCoprimeDiff (IsABand 0 1 32) bT_0_0_1.values cT_0_3_33.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_1 [rM_0_5_1_33_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_1_33_0) (by decide))
private theorem hP_0_5_1_113 : NoCoprimeDiff (IsABand 0 1 112) bT_0_0_1.values cT_0_3_113.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_1_177 : NoCoprimeDiff (IsABand 0 1 176) bT_0_0_1.values cT_0_3_177.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_49_17 : NoCoprimeDiff (IsABand 0 1 208) bT_0_0_49.values cT_0_3_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_49_33 : NoCoprimeDiff (IsABand 0 1 224) bT_0_0_49.values cT_0_3_33.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_49_113 : NoCoprimeDiff (IsABand 0 1 64) bT_0_0_49.values cT_0_3_113.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_49_177 : NoCoprimeDiff (IsABand 0 1 128) bT_0_0_49.values cT_0_3_177.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_49 [rM_0_5_49_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_49_177_0) (by decide))
private theorem hP_0_5_81_17 : NoCoprimeDiff (IsABand 0 1 176) bT_0_0_81.values cT_0_3_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_81_113 : NoCoprimeDiff (IsABand 0 1 32) bT_0_0_81.values cT_0_3_113.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_81 [rM_0_5_81_113_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_81_113_0) (by decide))
private theorem hP_0_5_129_17 : NoCoprimeDiff (IsABand 0 1 128) bT_0_0_129.values cT_0_3_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_129 [rM_0_5_129_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_129_17_0) (by decide))
private theorem hP_0_5_129_113 : NoCoprimeDiff (IsABand 0 1 224) bT_0_0_129.values cT_0_3_113.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_145_17 : NoCoprimeDiff (IsABand 0 1 112) bT_0_0_145.values cT_0_3_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_145_33 : NoCoprimeDiff (IsABand 0 1 128) bT_0_0_145.values cT_0_3_33.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_145 [rM_0_5_145_33_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_145_33_0) (by decide))
private theorem hP_0_5_145_113 : NoCoprimeDiff (IsABand 0 1 208) bT_0_0_145.values cT_0_3_113.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_145_177 : NoCoprimeDiff (IsABand 0 1 32) bT_0_0_145.values cT_0_3_177.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_145 [rM_0_5_145_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_145_177_0) (by decide))
private theorem hP_0_5_225_17 : NoCoprimeDiff (IsABand 0 1 32) bT_0_0_225.values cT_0_3_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_225 [rM_0_5_225_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_225_17_0) (by decide))
private theorem hP_0_5_225_113 : NoCoprimeDiff (IsABand 0 1 128) bT_0_0_225.values cT_0_3_113.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_225 [rM_0_5_225_113_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_225_113_0) (by decide))
def sbB_0_5_1 : Nat → List Nat
  | 1 => bT_0_0_1.values
  | 49 => bT_0_0_49.values
  | 81 => bT_0_0_81.values
  | 129 => bT_0_0_129.values
  | 145 => bT_0_0_145.values
  | 225 => bT_0_0_225.values
  | _ => []
def sbC_0_5_1 : Nat → List Nat
  | 17 => cT_0_3_17.values
  | 33 => cT_0_3_33.values
  | 113 => cT_0_3_113.values
  | 177 => cT_0_3_177.values
  | _ => []
theorem hSB_0_5_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 0 1 (a % 240) a) (hb : b ∈ sbB_0_5_1 (b % 240)) (hc : c ∈ sbC_0_5_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 1) (B := sbB_0_5_1) (C := sbC_0_5_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_5_1
  split
  · unfold sbC_0_5_1
    split
    · exact hP_0_5_1_17
    · exact hP_0_5_1_33
    · exact hP_0_5_1_113
    · exact hP_0_5_1_177
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_5_1
    split
    · exact hP_0_5_49_17
    · exact hP_0_5_49_33
    · exact hP_0_5_49_113
    · exact hP_0_5_49_177
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_5_1
    split
    · exact hP_0_5_81_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_5_81_113
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_5_1
    split
    · exact hP_0_5_129_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_5_129_113
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_5_1
    split
    · exact hP_0_5_145_17
    · exact hP_0_5_145_33
    · exact hP_0_5_145_113
    · exact hP_0_5_145_177
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_5_1
    split
    · exact hP_0_5_225_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_5_225_113
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
