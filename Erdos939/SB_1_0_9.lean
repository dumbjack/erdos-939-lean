module
public import Erdos939.ADefs
public import Erdos939.AOrbEq
public import Erdos939.AWrap_1_1
public import Erdos939.BT_1_2_0
public import Erdos939.BmBP_93
public import Erdos939.BmCP_22
public import Erdos939.BmC_1_0_9
public import Erdos939.CT_1_0_1
public import Erdos939.Mp_F_167
public import Erdos939.Mp_F_168
public import Erdos939.Mp_F_172
public import Erdos939.Mp_F_174
public import Erdos939.Mp_R_171
public import Erdos939.Mp_R_177

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_1_0_41_9 : NoCoprimeDiff (IsABand 1 1 208) bT_1_2_41.values cT_1_0_9.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_41_25 : NoCoprimeDiff (IsABand 1 1 224) bT_1_2_41.values cT_1_0_25.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_41_105 : NoCoprimeDiff (IsABand 1 1 64) bT_1_2_41.values cT_1_0_105.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_73_9 : NoCoprimeDiff (IsABand 1 1 176) bT_1_2_73.values cT_1_0_9.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_73_25 : NoCoprimeDiff (IsABand 1 1 192) bT_1_2_73.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_1_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_2_73 [rM_1_0_73_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_0_73_25_0) (by decide))
private theorem hP_1_0_73_105 : NoCoprimeDiff (IsABand 1 1 32) bT_1_2_73.values cT_1_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_105 [rM_1_0_73_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_0_73_105_0) (by decide))
private theorem hP_1_0_89_9 : NoCoprimeDiff (IsABand 1 1 160) bT_1_2_89.values cT_1_0_9.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_89_25 : NoCoprimeDiff (IsABand 1 1 176) bT_1_2_89.values cT_1_0_25.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_89_105 : NoCoprimeDiff (IsABand 1 1 16) bT_1_2_89.values cT_1_0_105.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_121_9 : NoCoprimeDiff (IsABand 1 1 128) bT_1_2_121.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_0_121_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_0_121_9_0) (by decide))
private theorem hP_1_0_121_25 : NoCoprimeDiff (IsABand 1 1 144) bT_1_2_121.values cT_1_0_25.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_121_105 : NoCoprimeDiff (IsABand 1 1 224) bT_1_2_121.values cT_1_0_105.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_137_9 : NoCoprimeDiff (IsABand 1 1 112) bT_1_2_137.values cT_1_0_9.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_137_25 : NoCoprimeDiff (IsABand 1 1 128) bT_1_2_137.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_25 [rM_1_0_137_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_0_137_25_0) (by decide))
private theorem hP_1_0_137_105 : NoCoprimeDiff (IsABand 1 1 208) bT_1_2_137.values cT_1_0_105.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_169_9 : NoCoprimeDiff (IsABand 1 1 80) bT_1_2_169.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_1_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_0_169_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_0_169_9_0) (by decide))
private theorem hP_1_0_169_25 : NoCoprimeDiff (IsABand 1 1 96) bT_1_2_169.values cT_1_0_25.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_169_105 : NoCoprimeDiff (IsABand 1 1 176) bT_1_2_169.values cT_1_0_105.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_217_9 : NoCoprimeDiff (IsABand 1 1 32) bT_1_2_217.values cT_1_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_9 [rM_1_0_217_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_0_217_9_0) (by decide))
private theorem hP_1_0_217_25 : NoCoprimeDiff (IsABand 1 1 48) bT_1_2_217.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hARev_1_1_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_2_217 [rM_1_0_217_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_0_217_25_0) (by decide))
private theorem hP_1_0_217_105 : NoCoprimeDiff (IsABand 1 1 128) bT_1_2_217.values cT_1_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_105 [rM_1_0_217_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_0_217_105_0) (by decide))
private theorem hP_1_0_233_9 : NoCoprimeDiff (IsABand 1 1 16) bT_1_2_233.values cT_1_0_9.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_1_0_233_25 : NoCoprimeDiff (IsABand 1 1 32) bT_1_2_233.values cT_1_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_25 [rM_1_0_233_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_0_233_25_0) (by decide))
private theorem hP_1_0_233_105 : NoCoprimeDiff (IsABand 1 1 112) bT_1_2_233.values cT_1_0_105.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
def sbB_1_0_9 : Nat → List Nat
  | 41 => bT_1_2_41.values
  | 73 => bT_1_2_73.values
  | 89 => bT_1_2_89.values
  | 121 => bT_1_2_121.values
  | 137 => bT_1_2_137.values
  | 169 => bT_1_2_169.values
  | 217 => bT_1_2_217.values
  | 233 => bT_1_2_233.values
  | _ => []
def sbC_1_0_9 : Nat → List Nat
  | 9 => cT_1_0_9.values
  | 25 => cT_1_0_25.values
  | 105 => cT_1_0_105.values
  | _ => []
theorem hSB_1_0_9 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 9) (hc16 : c % 16 = 9) (hA : IsABand 1 1 (a % 240) a) (hb : b ∈ sbB_1_0_9 (b % 240)) (hc : c ∈ sbC_1_0_9 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 1) (B := sbB_1_0_9) (C := sbC_1_0_9) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_0_9
  split
  · unfold sbC_1_0_9
    split
    · exact hP_1_0_41_9
    · exact hP_1_0_41_25
    · exact hP_1_0_41_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_0_9
    split
    · exact hP_1_0_73_9
    · exact hP_1_0_73_25
    · exact hP_1_0_73_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_0_9
    split
    · exact hP_1_0_89_9
    · exact hP_1_0_89_25
    · exact hP_1_0_89_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_0_9
    split
    · exact hP_1_0_121_9
    · exact hP_1_0_121_25
    · exact hP_1_0_121_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_0_9
    split
    · exact hP_1_0_137_9
    · exact hP_1_0_137_25
    · exact hP_1_0_137_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_0_9
    split
    · exact hP_1_0_169_9
    · exact hP_1_0_169_25
    · exact hP_1_0_169_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_0_9
    split
    · exact hP_1_0_217_9
    · exact hP_1_0_217_25
    · exact hP_1_0_217_105
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_0_9
    split
    · exact hP_1_0_233_9
    · exact hP_1_0_233_25
    · exact hP_1_0_233_105
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
