module
public import Erdos939.ADefs
public import Erdos939.AWrap_1_3
public import Erdos939.BT_1_1_10
public import Erdos939.BT_1_1_11
public import Erdos939.BT_1_1_12
public import Erdos939.BT_1_1_13
public import Erdos939.BT_1_1_14
public import Erdos939.BT_1_1_15
public import Erdos939.BT_1_1_3
public import Erdos939.BT_1_1_5
public import Erdos939.BT_1_1_6
public import Erdos939.BT_1_1_7
public import Erdos939.BT_1_1_8
public import Erdos939.BT_1_1_9
public import Erdos939.BmBP_76
public import Erdos939.BmBP_78
public import Erdos939.BmBP_79
public import Erdos939.BmBP_82
public import Erdos939.BmBP_84
public import Erdos939.BmBP_86
public import Erdos939.BmBP_87
public import Erdos939.BmBP_90
public import Erdos939.BmBP_91
public import Erdos939.BmBP_93
public import Erdos939.BmB_1_1_125
public import Erdos939.BmB_1_1_13
public import Erdos939.BmB_1_1_189
public import Erdos939.BmB_1_1_45
public import Erdos939.BmB_1_1_93
public import Erdos939.CT_1_1_0
public import Erdos939.CT_1_1_1
public import Erdos939.Dir_28
public import Erdos939.Dir_29
public import Erdos939.Dir_30
public import Erdos939.Dir_31
public import Erdos939.Mp_R_243
public import Erdos939.Mp_R_248
public import Erdos939.Mp_R_249
public import Erdos939.Mp_R_250
public import Erdos939.Mp_R_251
public import Erdos939.Mp_R_254
public import Erdos939.Mp_R_255
public import Erdos939.Mp_R_256
public import Erdos939.Mp_R_257
public import Erdos939.Mp_R_261
public import Erdos939.Mp_R_264
public import Erdos939.Mp_R_265
public import Erdos939.Mp_R_266
public import Erdos939.Mp_R_269
public import Erdos939.Mp_R_270
public import Erdos939.Mp_R_273
public import Erdos939.Mp_R_274
public import Erdos939.Mp_R_277
public import Erdos939.Mp_R_278
public import Erdos939.Mp_R_279
public import Erdos939.Mp_R_281
public import Erdos939.Mp_R_286
public import Erdos939.Mp_R_287
public import Erdos939.Mp_R_288
public import Erdos939.Mp_R_290
public import Erdos939.Mp_R_293
public import Erdos939.Mp_R_294
public import Erdos939.Mp_R_295
public import Erdos939.Mp_R_300
public import Erdos939.Mp_R_301
public import Erdos939.Mp_R_302
public import Erdos939.Mp_R_305
public import Erdos939.Mp_R_306
public import Erdos939.Mp_R_311
public import Erdos939.Mp_R_312
public import Erdos939.Mp_R_313
public import Erdos939.Mp_R_314
public import Erdos939.Mp_R_316
public import Erdos939.Mp_R_321
public import Erdos939.Mp_R_322
public import Erdos939.Mp_R_323
public import Erdos939.Mp_R_325

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_1_3_13_13 : NoCoprimeDiff (IsABand 1 3 0) bT_1_1_13.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_13 [rM_1_3_13_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_13_13_0) (by decide))
private theorem hP_1_3_13_45 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_13.values cT_1_1_45.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_13 [rM_1_3_13_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_13_45_0) (by decide))
private theorem hP_1_3_13_93 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_13.values cT_1_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_13 [rM_1_3_13_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_13_93_0) (by decide))
private theorem hP_1_3_13_125 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_13.values cT_1_1_125.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_13 [rM_1_3_13_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_13_125_0) (by decide))
private theorem hP_1_3_13_205 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_13.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_13 [rM_1_3_13_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_13_205_0) (by decide))
private theorem hP_1_3_29_13 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_29.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_29 [rM_1_3_29_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_29_13_0) (by decide))
private theorem hP_1_3_29_45 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_29.values cT_1_1_45.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_29 [rM_1_3_29_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_29_45_0) (by decide))
private theorem hP_1_3_29_93 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_29.values cT_1_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_29 [rM_1_3_29_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_29_93_0) (by decide))
private theorem hP_1_3_29_125 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_29.values cT_1_1_125.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_96 h) hDir_1_3_29_125
private theorem hP_1_3_29_205 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_29.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_29 [rM_1_3_29_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_29_205_0) (by decide))
private theorem hP_1_3_45_13 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_45.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_45 [rM_1_3_45_13_0,rM_1_3_45_13_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_45_13_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_45_13_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_61_13 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_61.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_61 [rM_1_3_61_13_0,rM_1_3_61_13_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_61_13_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_61_13_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_61_45 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_61.values cT_1_1_45.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_61 [rM_1_3_61_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_61_45_0) (by decide))
private theorem hP_1_3_61_93 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_61.values cT_1_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_61 [rM_1_3_61_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_61_93_0) (by decide))
private theorem hP_1_3_61_125 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_61.values cT_1_1_125.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_64 h) hDir_1_3_61_125
private theorem hP_1_3_61_205 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_61.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_61 [rM_1_3_61_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_61_205_0) (by decide))
private theorem hP_1_3_77_13 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_77.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_77 [rM_1_3_77_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_77_13_0) (by decide))
private theorem hP_1_3_77_45 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_77.values cT_1_1_45.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_77 [rM_1_3_77_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_77_45_0) (by decide))
private theorem hP_1_3_77_93 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_77.values cT_1_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_77 [rM_1_3_77_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_77_93_0) (by decide))
private theorem hP_1_3_77_125 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_77.values cT_1_1_125.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_48 h) hDir_1_3_77_125
private theorem hP_1_3_77_205 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_77.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_77 [rM_1_3_77_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_77_205_0) (by decide))
private theorem hP_1_3_93_13 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_93.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_93 [rM_1_3_93_13_0,rM_1_3_93_13_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_93_13_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_93_13_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_93_125 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_93.values cT_1_1_125.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_93 [rM_1_3_93_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_93_125_0) (by decide))
private theorem hP_1_3_93_205 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_93.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_93 [rM_1_3_93_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_93_205_0) (by decide))
private theorem hP_1_3_109_13 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_109.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_109 [rM_1_3_109_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_109_13_0) (by decide))
private theorem hP_1_3_109_45 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_109.values cT_1_1_45.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_176 h) hDir_1_3_109_45
private theorem hP_1_3_109_93 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_109.values cT_1_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_109 [rM_1_3_109_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_109_93_0) (by decide))
private theorem hP_1_3_109_125 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_109.values cT_1_1_125.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_16 h) hDir_1_3_109_125
private theorem hP_1_3_109_205 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_109.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_109 [rM_1_3_109_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_109_205_0) (by decide))
private theorem hP_1_3_125_13 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_125.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_125 [rM_1_3_125_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_125_13_0) (by decide))
private theorem hP_1_3_125_93 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_125.values cT_1_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_125 [rM_1_3_125_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_125_93_0) (by decide))
private theorem hP_1_3_141_13 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_141.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_141 [rM_1_3_141_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_141_13_0) (by decide))
private theorem hP_1_3_141_125 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_141.values cT_1_1_125.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_224 h) hDir_1_3_141_125
private theorem hP_1_3_141_205 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_141.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_141 [rM_1_3_141_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_141_205_0) (by decide))
private theorem hP_1_3_157_13 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_157.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_157 [rM_1_3_157_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_157_13_0) (by decide))
private theorem hP_1_3_157_45 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_157.values cT_1_1_45.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_157 [rM_1_3_157_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_157_45_0) (by decide))
private theorem hP_1_3_157_93 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_157.values cT_1_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_157 [rM_1_3_157_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_157_93_0) (by decide))
private theorem hP_1_3_157_125 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_157.values cT_1_1_125.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_208 h) hDir_1_3_157_125
private theorem hP_1_3_157_205 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_157.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_157 [rM_1_3_157_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_157_205_0) (by decide))
private theorem hP_1_3_173_13 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_173.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_173 [rM_1_3_173_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_173_13_0) (by decide))
private theorem hP_1_3_173_45 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_173.values cT_1_1_45.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_112 h) hDir_1_3_173_45
private theorem hP_1_3_173_93 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_173.values cT_1_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_173 [rM_1_3_173_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_173_93_0) (by decide))
private theorem hP_1_3_173_125 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_173.values cT_1_1_125.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_192 h) hDir_1_3_173_125
private theorem hP_1_3_173_205 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_173.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_173 [rM_1_3_173_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_173_205_0) (by decide))
private theorem hP_1_3_189_13 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_189.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_189 [rM_1_3_189_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_189_13_0) (by decide))
private theorem hP_1_3_189_125 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_189.values cT_1_1_125.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_189 [rM_1_3_189_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_189_125_0) (by decide))
private theorem hP_1_3_189_205 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_189.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_189 [rM_1_3_189_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_189_205_0) (by decide))
private theorem hP_1_3_205_13 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_205.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_205 [rM_1_3_205_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_205_13_0) (by decide))
private theorem hP_1_3_205_93 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_205.values cT_1_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_205 [rM_1_3_205_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_205_93_0) (by decide))
private theorem hP_1_3_221_13 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_221.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_221 [rM_1_3_221_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_221_13_0) (by decide))
private theorem hP_1_3_221_45 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_221.values cT_1_1_45.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_64 h) hDir_1_3_221_45
private theorem hP_1_3_221_93 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_221.values cT_1_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_221 [rM_1_3_221_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_221_93_0) (by decide))
private theorem hP_1_3_221_125 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_221.values cT_1_1_125.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_144 h) hDir_1_3_221_125
private theorem hP_1_3_221_205 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_221.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_221 [rM_1_3_221_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_221_205_0) (by decide))
private theorem hP_1_3_237_13 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_237.values cT_1_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_237 [rM_1_3_237_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_237_13_0) (by decide))
private theorem hP_1_3_237_125 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_237.values cT_1_1_125.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_128 h) hDir_1_3_237_125
private theorem hP_1_3_237_205 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_237.values cT_1_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_237 [rM_1_3_237_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_237_205_0) (by decide))
def sbB_1_3_13 : Nat → List Nat
  | 13 => bT_1_1_13.values
  | 29 => bT_1_1_29.values
  | 45 => bT_1_1_45.values
  | 61 => bT_1_1_61.values
  | 77 => bT_1_1_77.values
  | 93 => bT_1_1_93.values
  | 109 => bT_1_1_109.values
  | 125 => bT_1_1_125.values
  | 141 => bT_1_1_141.values
  | 157 => bT_1_1_157.values
  | 173 => bT_1_1_173.values
  | 189 => bT_1_1_189.values
  | 205 => bT_1_1_205.values
  | 221 => bT_1_1_221.values
  | 237 => bT_1_1_237.values
  | _ => []
def sbC_1_3_13 : Nat → List Nat
  | 13 => cT_1_1_13.values
  | 45 => cT_1_1_45.values
  | 93 => cT_1_1_93.values
  | 125 => cT_1_1_125.values
  | 205 => cT_1_1_205.values
  | _ => []
theorem hSB_1_3_13 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 13) (hc16 : c % 16 = 13) (hA : IsABand 1 3 (a % 240) a) (hb : b ∈ sbB_1_3_13 (b % 240)) (hc : c ∈ sbC_1_3_13 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 3) (B := sbB_1_3_13) (C := sbC_1_3_13) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_3_13
  split
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_13_13
    · exact hP_1_3_13_45
    · exact hP_1_3_13_93
    · exact hP_1_3_13_125
    · exact hP_1_3_13_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_29_13
    · exact hP_1_3_29_45
    · exact hP_1_3_29_93
    · exact hP_1_3_29_125
    · exact hP_1_3_29_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_45_13
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_61_13
    · exact hP_1_3_61_45
    · exact hP_1_3_61_93
    · exact hP_1_3_61_125
    · exact hP_1_3_61_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_77_13
    · exact hP_1_3_77_45
    · exact hP_1_3_77_93
    · exact hP_1_3_77_125
    · exact hP_1_3_77_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_93_13
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_93_125
    · exact hP_1_3_93_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_109_13
    · exact hP_1_3_109_45
    · exact hP_1_3_109_93
    · exact hP_1_3_109_125
    · exact hP_1_3_109_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_125_13
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_125_93
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_141_13
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_141_125
    · exact hP_1_3_141_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_157_13
    · exact hP_1_3_157_45
    · exact hP_1_3_157_93
    · exact hP_1_3_157_125
    · exact hP_1_3_157_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_173_13
    · exact hP_1_3_173_45
    · exact hP_1_3_173_93
    · exact hP_1_3_173_125
    · exact hP_1_3_173_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_189_13
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_189_125
    · exact hP_1_3_189_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_205_13
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_205_93
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_221_13
    · exact hP_1_3_221_45
    · exact hP_1_3_221_93
    · exact hP_1_3_221_125
    · exact hP_1_3_221_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_13
    split
    · exact hP_1_3_237_13
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_237_125
    · exact hP_1_3_237_205
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
