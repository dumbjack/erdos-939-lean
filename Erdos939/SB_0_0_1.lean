module
public import Erdos939.ADefs
public import Erdos939.AOrbEq
public import Erdos939.AWrap_0_1
public import Erdos939.BT_0_2_0
public import Erdos939.BmCP_15
public import Erdos939.BmCP_16
public import Erdos939.BmC_0_0_1
public import Erdos939.BmC_0_0_145
public import Erdos939.BmC_0_0_81
public import Erdos939.CT_0_0_0
public import Erdos939.CT_0_0_1
public import Erdos939.Dir_0
public import Erdos939.Dir_1
public import Erdos939.Mp_F_11
public import Erdos939.Mp_F_13
public import Erdos939.Mp_F_14
public import Erdos939.Mp_F_16
public import Erdos939.Mp_F_4
public import Erdos939.Mp_F_5
public import Erdos939.Mp_F_6
public import Erdos939.Mp_F_9

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_0_1_1 : NoCoprimeDiff (IsABand 0 1 0) bT_0_2_1.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_0 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_0_1_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_1_1_0) (by decide))
private theorem hP_0_0_1_49 : NoCoprimeDiff (IsABand 0 1 48) bT_0_2_1.values cT_0_0_49.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_1_48 h) hDir_0_0_1_49
private theorem hP_0_0_1_81 : NoCoprimeDiff (IsABand 0 1 80) bT_0_2_1.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_0_1_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_1_81_0) (by decide))
private theorem hP_0_0_1_129 : NoCoprimeDiff (IsABand 0 1 128) bT_0_2_1.values cT_0_0_129.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_1_128 h) hDir_0_0_1_129
private theorem hP_0_0_1_145 : NoCoprimeDiff (IsABand 0 1 144) bT_0_2_1.values cT_0_0_145.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_1_225 : NoCoprimeDiff (IsABand 0 1 224) bT_0_2_1.values cT_0_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_17_1 : NoCoprimeDiff (IsABand 0 1 224) bT_0_2_17.values cT_0_0_1.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_17_49 : NoCoprimeDiff (IsABand 0 1 32) bT_0_2_17.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_0_17_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_17_49_0) (by decide))
private theorem hP_0_0_17_81 : NoCoprimeDiff (IsABand 0 1 64) bT_0_2_17.values cT_0_0_81.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_17_129 : NoCoprimeDiff (IsABand 0 1 112) bT_0_2_17.values cT_0_0_129.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_17_145 : NoCoprimeDiff (IsABand 0 1 128) bT_0_2_17.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_0_17_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_17_145_0) (by decide))
private theorem hP_0_0_17_225 : NoCoprimeDiff (IsABand 0 1 208) bT_0_2_17.values cT_0_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_49_1 : NoCoprimeDiff (IsABand 0 1 192) bT_0_2_49.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_0_49_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_49_1_0) (by decide))
private theorem hP_0_0_49_49 : NoCoprimeDiff (IsABand 0 1 0) bT_0_2_49.values cT_0_0_49.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_1_0 h) hDir_0_0_49_49
private theorem hP_0_0_49_81 : NoCoprimeDiff (IsABand 0 1 32) bT_0_2_49.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_0_49_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_49_81_0) (by decide))
private theorem hP_0_0_49_129 : NoCoprimeDiff (IsABand 0 1 80) bT_0_2_49.values cT_0_0_129.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_1_80 h) hDir_0_0_49_129
private theorem hP_0_0_49_145 : NoCoprimeDiff (IsABand 0 1 96) bT_0_2_49.values cT_0_0_145.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_49_225 : NoCoprimeDiff (IsABand 0 1 176) bT_0_2_49.values cT_0_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_97_1 : NoCoprimeDiff (IsABand 0 1 144) bT_0_2_97.values cT_0_0_1.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_97_49 : NoCoprimeDiff (IsABand 0 1 192) bT_0_2_97.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_0_97_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_97_49_0) (by decide))
private theorem hP_0_0_97_81 : NoCoprimeDiff (IsABand 0 1 224) bT_0_2_97.values cT_0_0_81.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_97_129 : NoCoprimeDiff (IsABand 0 1 32) bT_0_2_97.values cT_0_0_129.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_1_32 h) hDir_0_0_97_129
private theorem hP_0_0_97_145 : NoCoprimeDiff (IsABand 0 1 48) bT_0_2_97.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_0_97_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_97_145_0) (by decide))
private theorem hP_0_0_97_225 : NoCoprimeDiff (IsABand 0 1 128) bT_0_2_97.values cT_0_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_225 [rM_0_0_97_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_97_225_0) (by decide))
private theorem hP_0_0_113_1 : NoCoprimeDiff (IsABand 0 1 128) bT_0_2_113.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_0_113_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_113_1_0) (by decide))
private theorem hP_0_0_113_49 : NoCoprimeDiff (IsABand 0 1 176) bT_0_2_113.values cT_0_0_49.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_113_81 : NoCoprimeDiff (IsABand 0 1 208) bT_0_2_113.values cT_0_0_81.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_113_129 : NoCoprimeDiff (IsABand 0 1 16) bT_0_2_113.values cT_0_0_129.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_113_145 : NoCoprimeDiff (IsABand 0 1 32) bT_0_2_113.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_0_113_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_113_145_0) (by decide))
private theorem hP_0_0_113_225 : NoCoprimeDiff (IsABand 0 1 112) bT_0_2_113.values cT_0_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_161_1 : NoCoprimeDiff (IsABand 0 1 80) bT_0_2_161.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_0_161_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_161_1_0) (by decide))
private theorem hP_0_0_161_49 : NoCoprimeDiff (IsABand 0 1 128) bT_0_2_161.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_0_161_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_161_49_0) (by decide))
private theorem hP_0_0_161_81 : NoCoprimeDiff (IsABand 0 1 160) bT_0_2_161.values cT_0_0_81.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_161_129 : NoCoprimeDiff (IsABand 0 1 208) bT_0_2_161.values cT_0_0_129.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_161_145 : NoCoprimeDiff (IsABand 0 1 224) bT_0_2_161.values cT_0_0_145.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_161_225 : NoCoprimeDiff (IsABand 0 1 64) bT_0_2_161.values cT_0_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_193_1 : NoCoprimeDiff (IsABand 0 1 48) bT_0_2_193.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_0_193_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_193_1_0) (by decide))
private theorem hP_0_0_193_49 : NoCoprimeDiff (IsABand 0 1 96) bT_0_2_193.values cT_0_0_49.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_193_81 : NoCoprimeDiff (IsABand 0 1 128) bT_0_2_193.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_0_193_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_193_81_0) (by decide))
private theorem hP_0_0_193_129 : NoCoprimeDiff (IsABand 0 1 176) bT_0_2_193.values cT_0_0_129.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_193_145 : NoCoprimeDiff (IsABand 0 1 192) bT_0_2_193.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_0_193_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_193_145_0) (by decide))
private theorem hP_0_0_193_225 : NoCoprimeDiff (IsABand 0 1 32) bT_0_2_193.values cT_0_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_225 [rM_0_0_193_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_193_225_0) (by decide))
private theorem hP_0_0_209_1 : NoCoprimeDiff (IsABand 0 1 32) bT_0_2_209.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_0_209_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_209_1_0) (by decide))
private theorem hP_0_0_209_49 : NoCoprimeDiff (IsABand 0 1 80) bT_0_2_209.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_1_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_0_209_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_0_209_49_0) (by decide))
private theorem hP_0_0_209_81 : NoCoprimeDiff (IsABand 0 1 112) bT_0_2_209.values cT_0_0_81.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_209_129 : NoCoprimeDiff (IsABand 0 1 160) bT_0_2_209.values cT_0_0_129.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_209_145 : NoCoprimeDiff (IsABand 0 1 176) bT_0_2_209.values cT_0_0_145.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
private theorem hP_0_0_209_225 : NoCoprimeDiff (IsABand 0 1 16) bT_0_2_209.values cT_0_0_225.values := fun _ _ _ _ _ ⟨⟨_, _, hv4, hv64, hp, _, hae, hu⟩, _, hra⟩ => by have hm := aSq_ra_mem_1 hv4 hv64 hp hu; rw [hae] at hra; rw [hra] at hm; exact absurd hm (by decide)
def sbB_0_0_1 : Nat → List Nat
  | 1 => bT_0_2_1.values
  | 17 => bT_0_2_17.values
  | 49 => bT_0_2_49.values
  | 97 => bT_0_2_97.values
  | 113 => bT_0_2_113.values
  | 161 => bT_0_2_161.values
  | 193 => bT_0_2_193.values
  | 209 => bT_0_2_209.values
  | _ => []
def sbC_0_0_1 : Nat → List Nat
  | 1 => cT_0_0_1.values
  | 49 => cT_0_0_49.values
  | 81 => cT_0_0_81.values
  | 129 => cT_0_0_129.values
  | 145 => cT_0_0_145.values
  | 225 => cT_0_0_225.values
  | _ => []
theorem hSB_0_0_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 0 1 (a % 240) a) (hb : b ∈ sbB_0_0_1 (b % 240)) (hc : c ∈ sbC_0_0_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 1) (B := sbB_0_0_1) (C := sbC_0_0_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_0_1
  split
  · unfold sbC_0_0_1
    split
    · exact hP_0_0_1_1
    · exact hP_0_0_1_49
    · exact hP_0_0_1_81
    · exact hP_0_0_1_129
    · exact hP_0_0_1_145
    · exact hP_0_0_1_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_0_1
    split
    · exact hP_0_0_17_1
    · exact hP_0_0_17_49
    · exact hP_0_0_17_81
    · exact hP_0_0_17_129
    · exact hP_0_0_17_145
    · exact hP_0_0_17_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_0_1
    split
    · exact hP_0_0_49_1
    · exact hP_0_0_49_49
    · exact hP_0_0_49_81
    · exact hP_0_0_49_129
    · exact hP_0_0_49_145
    · exact hP_0_0_49_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_0_1
    split
    · exact hP_0_0_97_1
    · exact hP_0_0_97_49
    · exact hP_0_0_97_81
    · exact hP_0_0_97_129
    · exact hP_0_0_97_145
    · exact hP_0_0_97_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_0_1
    split
    · exact hP_0_0_113_1
    · exact hP_0_0_113_49
    · exact hP_0_0_113_81
    · exact hP_0_0_113_129
    · exact hP_0_0_113_145
    · exact hP_0_0_113_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_0_1
    split
    · exact hP_0_0_161_1
    · exact hP_0_0_161_49
    · exact hP_0_0_161_81
    · exact hP_0_0_161_129
    · exact hP_0_0_161_145
    · exact hP_0_0_161_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_0_1
    split
    · exact hP_0_0_193_1
    · exact hP_0_0_193_49
    · exact hP_0_0_193_81
    · exact hP_0_0_193_129
    · exact hP_0_0_193_145
    · exact hP_0_0_193_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_0_1
    split
    · exact hP_0_0_209_1
    · exact hP_0_0_209_49
    · exact hP_0_0_209_81
    · exact hP_0_0_209_129
    · exact hP_0_0_209_145
    · exact hP_0_0_209_225
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
