module
public import Erdos939.ADefs
public import Erdos939.AOrbEq
public import Erdos939.AWrap_2_1
public import Erdos939.BT_2_2_0
public import Erdos939.BmC_2_0_1
public import Erdos939.BmC_2_0_145
public import Erdos939.BmC_2_0_225
public import Erdos939.BmC_2_0_81
public import Erdos939.CT_2_0_0
public import Erdos939.CT_2_0_1
public import Erdos939.CT_2_0_2
public import Erdos939.Mp_F_326
public import Erdos939.Mp_F_327
public import Erdos939.Mp_F_328
public import Erdos939.Mp_F_329
public import Erdos939.Mp_F_330
public import Erdos939.Mp_F_331
public import Erdos939.Mp_F_332
public import Erdos939.Mp_F_333
public import Erdos939.Mp_F_334
public import Erdos939.Mp_F_335

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_2_0_1_1 : NoCoprimeDiff (IsABand 2 1 0) bT_2_2_1.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_0 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_0_1_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_1_1_0) (by decide))
private theorem hP_2_0_1_81 : NoCoprimeDiff (IsABand 2 1 80) bT_2_2_1.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_0_1_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_1_81_0) (by decide))
private theorem hP_2_0_1_145 : NoCoprimeDiff (IsABand 2 1 144) bT_2_2_1.values cT_2_0_145.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_1_225 : NoCoprimeDiff (IsABand 2 1 224) bT_2_2_1.values cT_2_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_17_1 : NoCoprimeDiff (IsABand 2 1 224) bT_2_2_17.values cT_2_0_1.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_17_81 : NoCoprimeDiff (IsABand 2 1 64) bT_2_2_17.values cT_2_0_81.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_17_145 : NoCoprimeDiff (IsABand 2 1 128) bT_2_2_17.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_0_17_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_17_145_0) (by decide))
private theorem hP_2_0_17_225 : NoCoprimeDiff (IsABand 2 1 208) bT_2_2_17.values cT_2_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_49_1 : NoCoprimeDiff (IsABand 2 1 192) bT_2_2_49.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_0_49_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_49_1_0) (by decide))
private theorem hP_2_0_49_81 : NoCoprimeDiff (IsABand 2 1 32) bT_2_2_49.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_0_49_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_49_81_0) (by decide))
private theorem hP_2_0_49_145 : NoCoprimeDiff (IsABand 2 1 96) bT_2_2_49.values cT_2_0_145.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_49_225 : NoCoprimeDiff (IsABand 2 1 176) bT_2_2_49.values cT_2_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_97_1 : NoCoprimeDiff (IsABand 2 1 144) bT_2_2_97.values cT_2_0_1.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_97_81 : NoCoprimeDiff (IsABand 2 1 224) bT_2_2_97.values cT_2_0_81.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_97_145 : NoCoprimeDiff (IsABand 2 1 48) bT_2_2_97.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_0_97_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_97_145_0) (by decide))
private theorem hP_2_0_97_225 : NoCoprimeDiff (IsABand 2 1 128) bT_2_2_97.values cT_2_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_225 [rM_2_0_97_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_97_225_0) (by decide))
private theorem hP_2_0_113_1 : NoCoprimeDiff (IsABand 2 1 128) bT_2_2_113.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_0_113_1_0,rM_2_0_113_1_1,rM_2_0_113_1_2] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_0_113_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_0_113_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_0_113_1_2) (fun hc => False.elim (List.not_mem_nil hc))))) (by decide))
private theorem hP_2_0_113_81 : NoCoprimeDiff (IsABand 2 1 208) bT_2_2_113.values cT_2_0_81.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_113_145 : NoCoprimeDiff (IsABand 2 1 32) bT_2_2_113.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_0_113_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_113_145_0) (by decide))
private theorem hP_2_0_113_225 : NoCoprimeDiff (IsABand 2 1 112) bT_2_2_113.values cT_2_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_161_1 : NoCoprimeDiff (IsABand 2 1 80) bT_2_2_161.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_0_161_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_161_1_0) (by decide))
private theorem hP_2_0_161_81 : NoCoprimeDiff (IsABand 2 1 160) bT_2_2_161.values cT_2_0_81.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_161_145 : NoCoprimeDiff (IsABand 2 1 224) bT_2_2_161.values cT_2_0_145.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_161_225 : NoCoprimeDiff (IsABand 2 1 64) bT_2_2_161.values cT_2_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_193_1 : NoCoprimeDiff (IsABand 2 1 48) bT_2_2_193.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_0_193_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_193_1_0) (by decide))
private theorem hP_2_0_193_81 : NoCoprimeDiff (IsABand 2 1 128) bT_2_2_193.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_0_193_81_0,rM_2_0_193_81_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_0_193_81_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_0_193_81_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_2_0_193_145 : NoCoprimeDiff (IsABand 2 1 192) bT_2_2_193.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_0_193_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_193_145_0) (by decide))
private theorem hP_2_0_193_225 : NoCoprimeDiff (IsABand 2 1 32) bT_2_2_193.values cT_2_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_225 [rM_2_0_193_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_0_193_225_0) (by decide))
private theorem hP_2_0_209_1 : NoCoprimeDiff (IsABand 2 1 32) bT_2_2_209.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_0_209_1_0,rM_2_0_209_1_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_0_209_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_0_209_1_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_2_0_209_81 : NoCoprimeDiff (IsABand 2 1 112) bT_2_2_209.values cT_2_0_81.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_209_145 : NoCoprimeDiff (IsABand 2 1 176) bT_2_2_209.values cT_2_0_145.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_2_0_209_225 : NoCoprimeDiff (IsABand 2 1 16) bT_2_2_209.values cT_2_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
def sbB_2_0_1 : Nat → List Nat
  | 1 => bT_2_2_1.values
  | 17 => bT_2_2_17.values
  | 49 => bT_2_2_49.values
  | 97 => bT_2_2_97.values
  | 113 => bT_2_2_113.values
  | 161 => bT_2_2_161.values
  | 193 => bT_2_2_193.values
  | 209 => bT_2_2_209.values
  | _ => []
def sbC_2_0_1 : Nat → List Nat
  | 1 => cT_2_0_1.values
  | 81 => cT_2_0_81.values
  | 145 => cT_2_0_145.values
  | 225 => cT_2_0_225.values
  | _ => []
theorem hSB_2_0_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 2 1 (a % 240) a) (hb : b ∈ sbB_2_0_1 (b % 240)) (hc : c ∈ sbC_2_0_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 2 1) (B := sbB_2_0_1) (C := sbC_2_0_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_2_0_1
  split
  · unfold sbC_2_0_1
    split
    · exact hP_2_0_1_1
    · exact hP_2_0_1_81
    · exact hP_2_0_1_145
    · exact hP_2_0_1_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_0_1
    split
    · exact hP_2_0_17_1
    · exact hP_2_0_17_81
    · exact hP_2_0_17_145
    · exact hP_2_0_17_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_0_1
    split
    · exact hP_2_0_49_1
    · exact hP_2_0_49_81
    · exact hP_2_0_49_145
    · exact hP_2_0_49_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_0_1
    split
    · exact hP_2_0_97_1
    · exact hP_2_0_97_81
    · exact hP_2_0_97_145
    · exact hP_2_0_97_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_0_1
    split
    · exact hP_2_0_113_1
    · exact hP_2_0_113_81
    · exact hP_2_0_113_145
    · exact hP_2_0_113_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_0_1
    split
    · exact hP_2_0_161_1
    · exact hP_2_0_161_81
    · exact hP_2_0_161_145
    · exact hP_2_0_161_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_0_1
    split
    · exact hP_2_0_193_1
    · exact hP_2_0_193_81
    · exact hP_2_0_193_145
    · exact hP_2_0_193_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_0_1
    split
    · exact hP_2_0_209_1
    · exact hP_2_0_209_81
    · exact hP_2_0_209_145
    · exact hP_2_0_209_225
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
