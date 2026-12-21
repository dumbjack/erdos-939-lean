module
public import Erdos939.ADefs
public import Erdos939.AOrbEq
public import Erdos939.AWrap_0_1
public import Erdos939.BT_0_0_1
public import Erdos939.BT_0_0_2
public import Erdos939.BmBP_52
public import Erdos939.BmBP_53
public import Erdos939.BmB_0_0_25
public import Erdos939.BmB_0_0_9
public import Erdos939.CT_0_3_0
public import Erdos939.Dir_0
public import Erdos939.Dir_1
public import Erdos939.Mp_R_10
public import Erdos939.Mp_R_12
public import Erdos939.Mp_R_15
public import Erdos939.Mp_R_7

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_5_9_41 : NoCoprimeDiff (IsABand 0 1 32) bT_0_0_9.values cT_0_3_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_9 [rM_0_5_9_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_9_41_0) (by decide))
private theorem hP_0_5_9_73 : NoCoprimeDiff (IsABand 0 1 64) bT_0_0_9.values cT_0_3_73.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_25_41 : NoCoprimeDiff (IsABand 0 1 16) bT_0_0_25.values cT_0_3_41.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_25_57 : NoCoprimeDiff (IsABand 0 1 32) bT_0_0_25.values cT_0_3_57.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_5_25_57_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_25_57_0) (by decide))
private theorem hP_0_5_25_73 : NoCoprimeDiff (IsABand 0 1 48) bT_0_0_25.values cT_0_3_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_5_25_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_25_73_0) (by decide))
private theorem hP_0_5_25_153 : NoCoprimeDiff (IsABand 0 1 128) bT_0_0_25.values cT_0_3_153.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_5_25_153_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_25_153_0) (by decide))
private theorem hP_0_5_25_201 : NoCoprimeDiff (IsABand 0 1 176) bT_0_0_25.values cT_0_3_201.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_105_41 : NoCoprimeDiff (IsABand 0 1 176) bT_0_0_105.values cT_0_3_41.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_105_73 : NoCoprimeDiff (IsABand 0 1 208) bT_0_0_105.values cT_0_3_73.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_121_41 : NoCoprimeDiff (IsABand 0 1 160) bT_0_0_121.values cT_0_3_41.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_121_57 : NoCoprimeDiff (IsABand 0 1 176) bT_0_0_121.values cT_0_3_57.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_121_73 : NoCoprimeDiff (IsABand 0 1 192) bT_0_0_121.values cT_0_3_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_1_192 h) hDir_0_5_121_73
private theorem hP_0_5_121_153 : NoCoprimeDiff (IsABand 0 1 32) bT_0_0_121.values cT_0_3_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_1_32 h) hDir_0_5_121_153
private theorem hP_0_5_121_201 : NoCoprimeDiff (IsABand 0 1 80) bT_0_0_121.values cT_0_3_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_1_80 h) hDir_0_5_121_201
private theorem hP_0_5_169_41 : NoCoprimeDiff (IsABand 0 1 112) bT_0_0_169.values cT_0_3_41.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_169_57 : NoCoprimeDiff (IsABand 0 1 128) bT_0_0_169.values cT_0_3_57.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_169 [rM_0_5_169_57_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_169_57_0) (by decide))
private theorem hP_0_5_169_73 : NoCoprimeDiff (IsABand 0 1 144) bT_0_0_169.values cT_0_3_73.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_169_153 : NoCoprimeDiff (IsABand 0 1 224) bT_0_0_169.values cT_0_3_153.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_5_169_201 : NoCoprimeDiff (IsABand 0 1 32) bT_0_0_169.values cT_0_3_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_1_32 h) hDir_0_5_169_201
private theorem hP_0_5_201_41 : NoCoprimeDiff (IsABand 0 1 80) bT_0_0_201.values cT_0_3_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_1_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_201 [rM_0_5_201_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_5_201_41_0) (by decide))
private theorem hP_0_5_201_73 : NoCoprimeDiff (IsABand 0 1 112) bT_0_0_201.values cT_0_3_73.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
def sbB_0_5_9 : Nat → List Nat
  | 9 => bT_0_0_9.values
  | 25 => bT_0_0_25.values
  | 105 => bT_0_0_105.values
  | 121 => bT_0_0_121.values
  | 169 => bT_0_0_169.values
  | 201 => bT_0_0_201.values
  | _ => []
def sbC_0_5_9 : Nat → List Nat
  | 41 => cT_0_3_41.values
  | 57 => cT_0_3_57.values
  | 73 => cT_0_3_73.values
  | 153 => cT_0_3_153.values
  | 201 => cT_0_3_201.values
  | _ => []
theorem hSB_0_5_9 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 9) (hc16 : c % 16 = 9) (hA : IsABand 0 1 (a % 240) a) (hb : b ∈ sbB_0_5_9 (b % 240)) (hc : c ∈ sbC_0_5_9 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 1) (B := sbB_0_5_9) (C := sbC_0_5_9) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_5_9
  split
  · unfold sbC_0_5_9
    split
    · exact hP_0_5_9_41
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_5_9_73
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_5_9
    split
    · exact hP_0_5_25_41
    · exact hP_0_5_25_57
    · exact hP_0_5_25_73
    · exact hP_0_5_25_153
    · exact hP_0_5_25_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_5_9
    split
    · exact hP_0_5_105_41
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_5_105_73
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_5_9
    split
    · exact hP_0_5_121_41
    · exact hP_0_5_121_57
    · exact hP_0_5_121_73
    · exact hP_0_5_121_153
    · exact hP_0_5_121_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_5_9
    split
    · exact hP_0_5_169_41
    · exact hP_0_5_169_57
    · exact hP_0_5_169_73
    · exact hP_0_5_169_153
    · exact hP_0_5_169_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_5_9
    split
    · exact hP_0_5_201_41
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_5_201_73
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
