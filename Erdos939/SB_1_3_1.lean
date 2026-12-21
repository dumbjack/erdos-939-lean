module
public import Erdos939.ADefs
public import Erdos939.AWrap_1_3
public import Erdos939.BT_1_1_0
public import Erdos939.BT_1_1_10
public import Erdos939.BT_1_1_11
public import Erdos939.BT_1_1_12
public import Erdos939.BT_1_1_13
public import Erdos939.BT_1_1_14
public import Erdos939.BT_1_1_3
public import Erdos939.BT_1_1_5
public import Erdos939.BT_1_1_6
public import Erdos939.BT_1_1_7
public import Erdos939.BT_1_1_8
public import Erdos939.BT_1_1_9
public import Erdos939.BmBP_74
public import Erdos939.BmBP_75
public import Erdos939.BmBP_78
public import Erdos939.BmBP_80
public import Erdos939.BmBP_81
public import Erdos939.BmBP_82
public import Erdos939.BmBP_83
public import Erdos939.BmBP_85
public import Erdos939.BmBP_86
public import Erdos939.BmBP_88
public import Erdos939.BmBP_90
public import Erdos939.BmB_1_1_177
public import Erdos939.BmB_1_1_225
public import Erdos939.BmB_1_1_33
public import Erdos939.BmCP_23
public import Erdos939.CT_1_1_0
public import Erdos939.CT_1_1_1
public import Erdos939.Dir_28
public import Erdos939.Dir_29
public import Erdos939.Dir_30
public import Erdos939.Dir_31
public import Erdos939.Mp_F_309
public import Erdos939.Mp_F_310
public import Erdos939.Mp_R_243
public import Erdos939.Mp_R_247
public import Erdos939.Mp_R_250
public import Erdos939.Mp_R_254
public import Erdos939.Mp_R_257
public import Erdos939.Mp_R_258
public import Erdos939.Mp_R_260
public import Erdos939.Mp_R_261
public import Erdos939.Mp_R_265
public import Erdos939.Mp_R_266
public import Erdos939.Mp_R_267
public import Erdos939.Mp_R_269
public import Erdos939.Mp_R_270
public import Erdos939.Mp_R_274
public import Erdos939.Mp_R_278
public import Erdos939.Mp_R_279
public import Erdos939.Mp_R_287
public import Erdos939.Mp_R_288
public import Erdos939.Mp_R_290
public import Erdos939.Mp_R_291
public import Erdos939.Mp_R_293
public import Erdos939.Mp_R_294
public import Erdos939.Mp_R_301
public import Erdos939.Mp_R_306
public import Erdos939.Mp_R_311
public import Erdos939.Mp_R_313
public import Erdos939.Mp_R_315
public import Erdos939.Mp_R_321
public import Erdos939.Mp_R_323
public import Erdos939.Mp_R_324

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_1_3_1_17 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_1.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_1 [rM_1_3_1_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_1_17_0) (by decide))
private theorem hP_1_3_1_65 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_1.values cT_1_1_65.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_64 h) hDir_1_3_1_65
private theorem hP_1_3_1_177 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_1.values cT_1_1_177.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_176 h) hDir_1_3_1_177
private theorem hP_1_3_1_225 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_1.values cT_1_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_224 h) hDir_1_3_1_225
private theorem hP_1_3_17_17 : NoCoprimeDiff (IsABand 1 3 0) bT_1_1_17.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_17 [rM_1_3_17_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_17_17_0) (by decide))
private theorem hP_1_3_17_65 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_17.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_17 [rM_1_3_17_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_17_65_0) (by decide))
private theorem hP_1_3_17_177 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_17.values cT_1_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_17 [rM_1_3_17_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_17_177_0) (by decide))
private theorem hP_1_3_17_225 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_17.values cT_1_1_225.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_17 [rM_1_3_17_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_17_225_0) (by decide))
private theorem hP_1_3_33_17 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_33.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_33 [rM_1_3_33_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_33_17_0) (by decide))
private theorem hP_1_3_33_65 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_33.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_33 [rM_1_3_33_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_33_65_0) (by decide))
private theorem hP_1_3_49_17 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_49.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_17 [rM_1_3_49_17_0,rM_1_3_49_17_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_49_17_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_49_17_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_49_65 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_49.values cT_1_1_65.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_16 h) hDir_1_3_49_65
private theorem hP_1_3_49_177 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_49.values cT_1_1_177.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_128 h) hDir_1_3_49_177
private theorem hP_1_3_49_225 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_49.values cT_1_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_176 h) hDir_1_3_49_225
private theorem hP_1_3_65_17 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_65.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_65 [rM_1_3_65_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_65_17_0) (by decide))
private theorem hP_1_3_65_177 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_65.values cT_1_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_65 [rM_1_3_65_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_65_177_0) (by decide))
private theorem hP_1_3_81_17 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_81.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_81 [rM_1_3_81_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_81_17_0) (by decide))
private theorem hP_1_3_81_65 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_81.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_81 [rM_1_3_81_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_81_65_0) (by decide))
private theorem hP_1_3_97_17 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_97.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_97 [rM_1_3_97_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_97_17_0) (by decide))
private theorem hP_1_3_97_65 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_97.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_97 [rM_1_3_97_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_97_65_0) (by decide))
private theorem hP_1_3_97_177 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_97.values cT_1_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_97 [rM_1_3_97_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_97_177_0) (by decide))
private theorem hP_1_3_97_225 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_97.values cT_1_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_128 h) hDir_1_3_97_225
private theorem hP_1_3_113_17 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_113.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_113 [rM_1_3_113_17_0,rM_1_3_113_17_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_113_17_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_113_17_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_113_65 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_113.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_113 [rM_1_3_113_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_113_65_0) (by decide))
private theorem hP_1_3_113_177 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_113.values cT_1_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_113 [rM_1_3_113_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_113_177_0) (by decide))
private theorem hP_1_3_113_225 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_113.values cT_1_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_112 h) hDir_1_3_113_225
private theorem hP_1_3_129_17 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_129.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_129 [rM_1_3_129_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_129_17_0) (by decide))
private theorem hP_1_3_129_65 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_129.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_129 [rM_1_3_129_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_129_65_0) (by decide))
private theorem hP_1_3_145_17 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_145.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_145 [rM_1_3_145_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_145_17_0) (by decide))
private theorem hP_1_3_145_177 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_145.values cT_1_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_145 [rM_1_3_145_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_145_177_0) (by decide))
private theorem hP_1_3_161_17 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_161.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_161 [rM_1_3_161_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_161_17_0) (by decide))
private theorem hP_1_3_161_65 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_161.values cT_1_1_65.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_144 h) hDir_1_3_161_65
private theorem hP_1_3_161_177 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_161.values cT_1_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_161 [rM_1_3_161_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_161_177_0) (by decide))
private theorem hP_1_3_161_225 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_161.values cT_1_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_64 h) hDir_1_3_161_225
private theorem hP_1_3_177_17 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_177.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_177 [rM_1_3_177_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_177_17_0) (by decide))
private theorem hP_1_3_177_65 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_177.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_177 [rM_1_3_177_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_177_65_0) (by decide))
private theorem hP_1_3_193_17 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_193.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_193 [rM_1_3_193_17_0,rM_1_3_193_17_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_193_17_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_193_17_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_193_65 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_193.values cT_1_1_65.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_112 h) hDir_1_3_193_65
private theorem hP_1_3_193_177 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_193.values cT_1_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_193 [rM_1_3_193_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_193_177_0) (by decide))
private theorem hP_1_3_193_225 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_193.values cT_1_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_32 h) hDir_1_3_193_225
private theorem hP_1_3_209_17 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_209.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_209 [rM_1_3_209_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_209_17_0) (by decide))
private theorem hP_1_3_209_65 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_209.values cT_1_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_209 [rM_1_3_209_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_209_65_0) (by decide))
private theorem hP_1_3_209_177 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_209.values cT_1_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_209 [rM_1_3_209_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_209_177_0) (by decide))
private theorem hP_1_3_209_225 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_209.values cT_1_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_16 h) hDir_1_3_209_225
private theorem hP_1_3_225_17 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_225.values cT_1_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_225 [rM_1_3_225_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_225_17_0) (by decide))
def sbB_1_3_1 : Nat → List Nat
  | 1 => bT_1_1_1.values
  | 17 => bT_1_1_17.values
  | 33 => bT_1_1_33.values
  | 49 => bT_1_1_49.values
  | 65 => bT_1_1_65.values
  | 81 => bT_1_1_81.values
  | 97 => bT_1_1_97.values
  | 113 => bT_1_1_113.values
  | 129 => bT_1_1_129.values
  | 145 => bT_1_1_145.values
  | 161 => bT_1_1_161.values
  | 177 => bT_1_1_177.values
  | 193 => bT_1_1_193.values
  | 209 => bT_1_1_209.values
  | 225 => bT_1_1_225.values
  | _ => []
def sbC_1_3_1 : Nat → List Nat
  | 17 => cT_1_1_17.values
  | 65 => cT_1_1_65.values
  | 177 => cT_1_1_177.values
  | 225 => cT_1_1_225.values
  | _ => []
theorem hSB_1_3_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 1 3 (a % 240) a) (hb : b ∈ sbB_1_3_1 (b % 240)) (hc : c ∈ sbC_1_3_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 3) (B := sbB_1_3_1) (C := sbC_1_3_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_3_1
  split
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_1_17
    · exact hP_1_3_1_65
    · exact hP_1_3_1_177
    · exact hP_1_3_1_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_17_17
    · exact hP_1_3_17_65
    · exact hP_1_3_17_177
    · exact hP_1_3_17_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_33_17
    · exact hP_1_3_33_65
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_49_17
    · exact hP_1_3_49_65
    · exact hP_1_3_49_177
    · exact hP_1_3_49_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_65_17
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_65_177
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_81_17
    · exact hP_1_3_81_65
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_97_17
    · exact hP_1_3_97_65
    · exact hP_1_3_97_177
    · exact hP_1_3_97_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_113_17
    · exact hP_1_3_113_65
    · exact hP_1_3_113_177
    · exact hP_1_3_113_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_129_17
    · exact hP_1_3_129_65
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_145_17
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_145_177
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_161_17
    · exact hP_1_3_161_65
    · exact hP_1_3_161_177
    · exact hP_1_3_161_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_177_17
    · exact hP_1_3_177_65
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_193_17
    · exact hP_1_3_193_65
    · exact hP_1_3_193_177
    · exact hP_1_3_193_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_209_17
    · exact hP_1_3_209_65
    · exact hP_1_3_209_177
    · exact hP_1_3_209_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_1
    split
    · exact hP_1_3_225_17
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
