module
public import Erdos939.ADefs
public import Erdos939.AOrbEq
public import Erdos939.AWrap_0_0
public import Erdos939.BT_0_0_0
public import Erdos939.BT_0_0_1
public import Erdos939.BT_0_0_2
public import Erdos939.BmBP_52
public import Erdos939.BmB_0_0_1
public import Erdos939.CT_0_2_0
public import Erdos939.Dir_0
public import Erdos939.Mp_R_0
public import Erdos939.Mp_R_1

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_4_1_17 : NoCoprimeDiff (IsABand 0 0 16) bT_0_0_1.values cT_0_2_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_0_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_1 [rM_0_4_1_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_4_1_17_0) (by decide))
private theorem hP_0_4_1_65 : NoCoprimeDiff (IsABand 0 0 64) bT_0_0_1.values cT_0_2_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_0_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_1 [rM_0_4_1_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_4_1_65_0) (by decide))
private theorem hP_0_4_1_113 : NoCoprimeDiff (IsABand 0 0 112) bT_0_0_1.values cT_0_2_113.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_49_17 : NoCoprimeDiff (IsABand 0 0 208) bT_0_0_49.values cT_0_2_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_49_65 : NoCoprimeDiff (IsABand 0 0 16) bT_0_0_49.values cT_0_2_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_0_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_49 [rM_0_4_49_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_4_49_65_0) (by decide))
private theorem hP_0_4_49_113 : NoCoprimeDiff (IsABand 0 0 64) bT_0_0_49.values cT_0_2_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_0_64 h) hDir_0_4_49_113
private theorem hP_0_4_81_17 : NoCoprimeDiff (IsABand 0 0 176) bT_0_0_81.values cT_0_2_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_81_65 : NoCoprimeDiff (IsABand 0 0 224) bT_0_0_81.values cT_0_2_65.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_81_113 : NoCoprimeDiff (IsABand 0 0 32) bT_0_0_81.values cT_0_2_113.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_129_17 : NoCoprimeDiff (IsABand 0 0 128) bT_0_0_129.values cT_0_2_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_129_65 : NoCoprimeDiff (IsABand 0 0 176) bT_0_0_129.values cT_0_2_65.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_129_113 : NoCoprimeDiff (IsABand 0 0 224) bT_0_0_129.values cT_0_2_113.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_145_17 : NoCoprimeDiff (IsABand 0 0 112) bT_0_0_145.values cT_0_2_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_145_113 : NoCoprimeDiff (IsABand 0 0 208) bT_0_0_145.values cT_0_2_113.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_225_17 : NoCoprimeDiff (IsABand 0 0 32) bT_0_0_225.values cT_0_2_17.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_225_113 : NoCoprimeDiff (IsABand 0 0 128) bT_0_0_225.values cT_0_2_113.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
def sbB_0_4_1 : Nat → List Nat
  | 1 => bT_0_0_1.values
  | 49 => bT_0_0_49.values
  | 81 => bT_0_0_81.values
  | 129 => bT_0_0_129.values
  | 145 => bT_0_0_145.values
  | 225 => bT_0_0_225.values
  | _ => []
def sbC_0_4_1 : Nat → List Nat
  | 17 => cT_0_2_17.values
  | 65 => cT_0_2_65.values
  | 113 => cT_0_2_113.values
  | _ => []
theorem hSB_0_4_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 0 0 (a % 240) a) (hb : b ∈ sbB_0_4_1 (b % 240)) (hc : c ∈ sbC_0_4_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 0) (B := sbB_0_4_1) (C := sbC_0_4_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_4_1
  split
  · unfold sbC_0_4_1
    split
    · exact hP_0_4_1_17
    · exact hP_0_4_1_65
    · exact hP_0_4_1_113
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_4_1
    split
    · exact hP_0_4_49_17
    · exact hP_0_4_49_65
    · exact hP_0_4_49_113
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_4_1
    split
    · exact hP_0_4_81_17
    · exact hP_0_4_81_65
    · exact hP_0_4_81_113
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_4_1
    split
    · exact hP_0_4_129_17
    · exact hP_0_4_129_65
    · exact hP_0_4_129_113
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_4_1
    split
    · exact hP_0_4_145_17
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_4_145_113
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_4_1
    split
    · exact hP_0_4_225_17
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_4_225_113
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
