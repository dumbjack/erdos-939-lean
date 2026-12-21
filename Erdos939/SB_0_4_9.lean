module
public import Erdos939.ADefs
public import Erdos939.AOrbEq
public import Erdos939.AWrap_0_0
public import Erdos939.BT_0_0_1
public import Erdos939.BT_0_0_2
public import Erdos939.BmBP_52
public import Erdos939.BmB_0_0_25
public import Erdos939.BmB_0_0_9
public import Erdos939.CT_0_2_0
public import Erdos939.Dir_0
public import Erdos939.Mp_R_0
public import Erdos939.Mp_R_1
public import Erdos939.Mp_R_2
public import Erdos939.Mp_R_3

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_4_9_41 : NoCoprimeDiff (IsABand 0 0 32) bT_0_0_9.values cT_0_2_41.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_9_73 : NoCoprimeDiff (IsABand 0 0 64) bT_0_0_9.values cT_0_2_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_0_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_9 [rM_0_4_9_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_4_9_73_0) (by decide))
private theorem hP_0_4_9_89 : NoCoprimeDiff (IsABand 0 0 80) bT_0_0_9.values cT_0_2_89.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_9_137 : NoCoprimeDiff (IsABand 0 0 128) bT_0_0_9.values cT_0_2_137.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_9_185 : NoCoprimeDiff (IsABand 0 0 176) bT_0_0_9.values cT_0_2_185.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_25_41 : NoCoprimeDiff (IsABand 0 0 16) bT_0_0_25.values cT_0_2_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_0_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_4_25_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_4_25_41_0) (by decide))
private theorem hP_0_4_25_73 : NoCoprimeDiff (IsABand 0 0 48) bT_0_0_25.values cT_0_2_73.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_25_89 : NoCoprimeDiff (IsABand 0 0 64) bT_0_0_25.values cT_0_2_89.values := noCoprimeDiff_mono (fun _ h => hARev_0_0_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_25 [rM_0_4_25_89_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_4_25_89_0) (by decide))
private theorem hP_0_4_25_137 : NoCoprimeDiff (IsABand 0 0 112) bT_0_0_25.values cT_0_2_137.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_105_41 : NoCoprimeDiff (IsABand 0 0 176) bT_0_0_105.values cT_0_2_41.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_105_73 : NoCoprimeDiff (IsABand 0 0 208) bT_0_0_105.values cT_0_2_73.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_105_89 : NoCoprimeDiff (IsABand 0 0 224) bT_0_0_105.values cT_0_2_89.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_105_137 : NoCoprimeDiff (IsABand 0 0 32) bT_0_0_105.values cT_0_2_137.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_121_41 : NoCoprimeDiff (IsABand 0 0 160) bT_0_0_121.values cT_0_2_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_0_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_121 [rM_0_4_121_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_4_121_41_0) (by decide))
private theorem hP_0_4_121_73 : NoCoprimeDiff (IsABand 0 0 192) bT_0_0_121.values cT_0_2_73.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_121_89 : NoCoprimeDiff (IsABand 0 0 208) bT_0_0_121.values cT_0_2_89.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_121_137 : NoCoprimeDiff (IsABand 0 0 16) bT_0_0_121.values cT_0_2_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_0_16 h) hDir_0_4_121_137
private theorem hP_0_4_121_185 : NoCoprimeDiff (IsABand 0 0 64) bT_0_0_121.values cT_0_2_185.values := noCoprimeDiff_mono (fun _ h => hARev_0_0_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_121 [rM_0_4_121_185_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_4_121_185_0) (by decide))
private theorem hP_0_4_169_41 : NoCoprimeDiff (IsABand 0 0 112) bT_0_0_169.values cT_0_2_41.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_169_73 : NoCoprimeDiff (IsABand 0 0 144) bT_0_0_169.values cT_0_2_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_0_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_0_169 [rM_0_4_169_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_4_169_73_0) (by decide))
private theorem hP_0_4_169_89 : NoCoprimeDiff (IsABand 0 0 160) bT_0_0_169.values cT_0_2_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_0_160 h) hDir_0_4_169_89
private theorem hP_0_4_169_137 : NoCoprimeDiff (IsABand 0 0 208) bT_0_0_169.values cT_0_2_137.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_169_185 : NoCoprimeDiff (IsABand 0 0 16) bT_0_0_169.values cT_0_2_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_0_16 h) hDir_0_4_169_185
private theorem hP_0_4_201_41 : NoCoprimeDiff (IsABand 0 0 80) bT_0_0_201.values cT_0_2_41.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_201_73 : NoCoprimeDiff (IsABand 0 0 112) bT_0_0_201.values cT_0_2_73.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_201_89 : NoCoprimeDiff (IsABand 0 0 128) bT_0_0_201.values cT_0_2_89.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_201_137 : NoCoprimeDiff (IsABand 0 0 176) bT_0_0_201.values cT_0_2_137.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_4_201_185 : NoCoprimeDiff (IsABand 0 0 224) bT_0_0_201.values cT_0_2_185.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_0 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
def sbB_0_4_9 : Nat → List Nat
  | 9 => bT_0_0_9.values
  | 25 => bT_0_0_25.values
  | 105 => bT_0_0_105.values
  | 121 => bT_0_0_121.values
  | 169 => bT_0_0_169.values
  | 201 => bT_0_0_201.values
  | _ => []
def sbC_0_4_9 : Nat → List Nat
  | 41 => cT_0_2_41.values
  | 73 => cT_0_2_73.values
  | 89 => cT_0_2_89.values
  | 137 => cT_0_2_137.values
  | 185 => cT_0_2_185.values
  | _ => []
theorem hSB_0_4_9 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 9) (hc16 : c % 16 = 9) (hA : IsABand 0 0 (a % 240) a) (hb : b ∈ sbB_0_4_9 (b % 240)) (hc : c ∈ sbC_0_4_9 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 0) (B := sbB_0_4_9) (C := sbC_0_4_9) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_4_9
  split
  · unfold sbC_0_4_9
    split
    · exact hP_0_4_9_41
    · exact hP_0_4_9_73
    · exact hP_0_4_9_89
    · exact hP_0_4_9_137
    · exact hP_0_4_9_185
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_4_9
    split
    · exact hP_0_4_25_41
    · exact hP_0_4_25_73
    · exact hP_0_4_25_89
    · exact hP_0_4_25_137
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_4_9
    split
    · exact hP_0_4_105_41
    · exact hP_0_4_105_73
    · exact hP_0_4_105_89
    · exact hP_0_4_105_137
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_4_9
    split
    · exact hP_0_4_121_41
    · exact hP_0_4_121_73
    · exact hP_0_4_121_89
    · exact hP_0_4_121_137
    · exact hP_0_4_121_185
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_4_9
    split
    · exact hP_0_4_169_41
    · exact hP_0_4_169_73
    · exact hP_0_4_169_89
    · exact hP_0_4_169_137
    · exact hP_0_4_169_185
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_4_9
    split
    · exact hP_0_4_201_41
    · exact hP_0_4_201_73
    · exact hP_0_4_201_89
    · exact hP_0_4_201_137
    · exact hP_0_4_201_185
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
