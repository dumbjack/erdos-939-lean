import ADefs
import AWrap_1_3
import BT_1_1_10
import BT_1_1_11
import BT_1_1_12
import BT_1_1_13
import BT_1_1_14
import BT_1_1_2
import BT_1_1_4
import BT_1_1_5
import BT_1_1_6
import BT_1_1_7
import BT_1_1_8
import BT_1_1_9
import BmBP_76
import BmBP_79
import BmBP_83
import BmBP_85
import BmBP_87
import BmBP_89
import BmBP_90
import BmBP_92
import BmB_1_1_103
import BmB_1_1_135
import BmB_1_1_183
import BmB_1_1_39
import BmB_1_1_55
import BmB_1_1_7
import BmB_1_1_87
import BmCP_22
import BmCP_24
import CT_1_1_0
import CT_1_1_1
import Dir_28
import Dir_29
import Dir_30
import Dir_31
import Mp_F_245
import Mp_F_246
import Mp_F_253
import Mp_F_259
import Mp_F_268
import Mp_F_272
import Mp_F_284
import Mp_F_298
import Mp_F_310
import Mp_F_319
import Mp_R_240
import Mp_R_241
import Mp_R_242
import Mp_R_244
import Mp_R_247
import Mp_R_248
import Mp_R_249
import Mp_R_254
import Mp_R_255
import Mp_R_256
import Mp_R_257
import Mp_R_258
import Mp_R_260
import Mp_R_261
import Mp_R_264
import Mp_R_265
import Mp_R_266
import Mp_R_267
import Mp_R_269
import Mp_R_270
import Mp_R_271
import Mp_R_274
import Mp_R_277
import Mp_R_278
import Mp_R_279
import Mp_R_280
import Mp_R_285
import Mp_R_286
import Mp_R_287
import Mp_R_288
import Mp_R_290
import Mp_R_291
import Mp_R_293
import Mp_R_294
import Mp_R_295
import Mp_R_300
import Mp_R_301
import Mp_R_303
import Mp_R_305
import Mp_R_306
import Mp_R_311
import Mp_R_313
import Mp_R_315
import Mp_R_322
import Mp_R_323
import Mp_R_324
import Mp_R_325
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_1_3_7_7 : NoCoprimeDiff (IsABand 1 3 0) bT_1_1_7.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_7 [rM_1_3_7_7_0,rM_1_3_7_7_1,rM_1_3_7_7_2] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_7_7_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_7_7_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_7_7_2) (fun hc => False.elim (List.not_mem_nil hc))))) (by decide))
private theorem hP_1_3_7_23 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_7.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_7 [rM_1_3_7_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_7_23_0) (by decide))
private theorem hP_1_3_7_55 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_7.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_7 [rM_1_3_7_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_7_55_0) (by decide))
private theorem hP_1_3_7_87 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_7.values cT_1_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_7 [rM_1_3_7_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_7_87_0) (by decide))
private theorem hP_1_3_7_135 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_7.values cT_1_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_7 [rM_1_3_7_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_7_135_0) (by decide))
private theorem hP_1_3_7_183 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_7.values cT_1_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_7 [rM_1_3_7_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_7_183_0) (by decide))
private theorem hP_1_3_7_215 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_7.values cT_1_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_7 [rM_1_3_7_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_7_215_0) (by decide))
private theorem hP_1_3_23_7 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_23.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_7 [rM_1_3_23_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_23_7_0) (by decide))
private theorem hP_1_3_23_23 : NoCoprimeDiff (IsABand 1 3 0) bT_1_1_23.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_23 [rM_1_3_23_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_23_23_0) (by decide))
private theorem hP_1_3_23_55 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_23.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_23 [rM_1_3_23_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_23_55_0) (by decide))
private theorem hP_1_3_23_87 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_23.values cT_1_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_23 [rM_1_3_23_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_23_87_0) (by decide))
private theorem hP_1_3_23_135 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_23.values cT_1_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_23 [rM_1_3_23_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_23_135_0) (by decide))
private theorem hP_1_3_23_183 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_23.values cT_1_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_23 [rM_1_3_23_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_23_183_0) (by decide))
private theorem hP_1_3_23_215 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_23.values cT_1_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_23 [rM_1_3_23_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_23_215_0) (by decide))
private theorem hP_1_3_39_7 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_39.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_39 [rM_1_3_39_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_39_7_0) (by decide))
private theorem hP_1_3_39_23 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_39.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_39 [rM_1_3_39_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_39_23_0) (by decide))
private theorem hP_1_3_39_55 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_39.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_39 [rM_1_3_39_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_39_55_0) (by decide))
private theorem hP_1_3_39_215 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_39.values cT_1_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_39 [rM_1_3_39_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_39_215_0) (by decide))
private theorem hP_1_3_55_7 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_55.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_55 [rM_1_3_55_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_55_7_0) (by decide))
private theorem hP_1_3_55_23 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_55.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_55 [rM_1_3_55_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_55_23_0) (by decide))
private theorem hP_1_3_55_87 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_55.values cT_1_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_55 [rM_1_3_55_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_55_87_0) (by decide))
private theorem hP_1_3_55_183 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_55.values cT_1_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_55 [rM_1_3_55_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_55_183_0) (by decide))
private theorem hP_1_3_71_7 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_71.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_7 [rM_1_3_71_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_71_7_0) (by decide))
private theorem hP_1_3_71_23 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_71.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_71 [rM_1_3_71_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_71_23_0) (by decide))
private theorem hP_1_3_71_55 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_71.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_71 [rM_1_3_71_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_71_55_0) (by decide))
private theorem hP_1_3_71_87 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_71.values cT_1_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_71 [rM_1_3_71_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_71_87_0) (by decide))
private theorem hP_1_3_71_135 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_71.values cT_1_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_71 [rM_1_3_71_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_71_135_0) (by decide))
private theorem hP_1_3_71_183 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_71.values cT_1_1_183.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_112 h) hDir_1_3_71_183
private theorem hP_1_3_71_215 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_71.values cT_1_1_215.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_144 h) hDir_1_3_71_215
private theorem hP_1_3_87_7 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_87.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_87 [rM_1_3_87_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_87_7_0) (by decide))
private theorem hP_1_3_87_23 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_87.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_87 [rM_1_3_87_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_87_23_0) (by decide))
private theorem hP_1_3_87_55 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_87.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_87 [rM_1_3_87_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_87_55_0) (by decide))
private theorem hP_1_3_87_215 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_87.values cT_1_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_87 [rM_1_3_87_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_87_215_0) (by decide))
private theorem hP_1_3_103_7 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_103.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_103 [rM_1_3_103_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_103_7_0) (by decide))
private theorem hP_1_3_103_23 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_103.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_103 [rM_1_3_103_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_103_23_0) (by decide))
private theorem hP_1_3_103_55 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_103.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_103 [rM_1_3_103_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_103_55_0) (by decide))
private theorem hP_1_3_103_87 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_103.values cT_1_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_103 [rM_1_3_103_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_103_87_0) (by decide))
private theorem hP_1_3_103_135 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_103.values cT_1_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_103 [rM_1_3_103_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_103_135_0) (by decide))
private theorem hP_1_3_103_183 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_103.values cT_1_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_103 [rM_1_3_103_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_103_183_0) (by decide))
private theorem hP_1_3_103_215 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_103.values cT_1_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_103 [rM_1_3_103_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_103_215_0) (by decide))
private theorem hP_1_3_119_7 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_119.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_7 [rM_1_3_119_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_119_7_0) (by decide))
private theorem hP_1_3_119_23 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_119.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_119 [rM_1_3_119_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_119_23_0) (by decide))
private theorem hP_1_3_119_55 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_119.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_119 [rM_1_3_119_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_119_55_0) (by decide))
private theorem hP_1_3_119_87 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_119.values cT_1_1_87.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_87 [rM_1_3_119_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_119_87_0) (by decide))
private theorem hP_1_3_119_135 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_119.values cT_1_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_119 [rM_1_3_119_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_119_135_0) (by decide))
private theorem hP_1_3_119_183 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_119.values cT_1_1_183.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_64 h) hDir_1_3_119_183
private theorem hP_1_3_119_215 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_119.values cT_1_1_215.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_96 h) hDir_1_3_119_215
private theorem hP_1_3_135_7 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_135.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_135 [rM_1_3_135_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_135_7_0) (by decide))
private theorem hP_1_3_135_23 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_135.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_135 [rM_1_3_135_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_135_23_0) (by decide))
private theorem hP_1_3_151_7 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_151.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_7 [rM_1_3_151_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_151_7_0) (by decide))
private theorem hP_1_3_151_23 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_151.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_151 [rM_1_3_151_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_151_23_0) (by decide))
private theorem hP_1_3_151_55 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_151.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_151 [rM_1_3_151_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_151_55_0) (by decide))
private theorem hP_1_3_151_87 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_151.values cT_1_1_87.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_87 [rM_1_3_151_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_151_87_0) (by decide))
private theorem hP_1_3_151_135 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_151.values cT_1_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_151 [rM_1_3_151_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_151_135_0) (by decide))
private theorem hP_1_3_151_183 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_151.values cT_1_1_183.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_32 h) hDir_1_3_151_183
private theorem hP_1_3_151_215 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_151.values cT_1_1_215.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_64 h) hDir_1_3_151_215
private theorem hP_1_3_167_7 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_167.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_7 [rM_1_3_167_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_167_7_0) (by decide))
private theorem hP_1_3_167_23 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_167.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_167 [rM_1_3_167_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_167_23_0) (by decide))
private theorem hP_1_3_167_55 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_167.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_167 [rM_1_3_167_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_167_55_0) (by decide))
private theorem hP_1_3_167_87 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_167.values cT_1_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_167 [rM_1_3_167_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_167_87_0) (by decide))
private theorem hP_1_3_167_135 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_167.values cT_1_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_167 [rM_1_3_167_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_167_135_0) (by decide))
private theorem hP_1_3_167_183 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_167.values cT_1_1_183.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_16 h) hDir_1_3_167_183
private theorem hP_1_3_167_215 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_167.values cT_1_1_215.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_48 h) hDir_1_3_167_215
private theorem hP_1_3_183_7 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_183.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_183 [rM_1_3_183_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_183_7_0) (by decide))
private theorem hP_1_3_183_23 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_183.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_183 [rM_1_3_183_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_183_23_0) (by decide))
private theorem hP_1_3_183_55 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_183.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_183 [rM_1_3_183_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_183_55_0) (by decide))
private theorem hP_1_3_183_215 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_183.values cT_1_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_183 [rM_1_3_183_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_183_215_0) (by decide))
private theorem hP_1_3_199_7 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_199.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_7 [rM_1_3_199_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_199_7_0) (by decide))
private theorem hP_1_3_199_23 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_199.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_199 [rM_1_3_199_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_199_23_0) (by decide))
private theorem hP_1_3_199_55 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_199.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_199 [rM_1_3_199_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_199_55_0) (by decide))
private theorem hP_1_3_199_87 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_199.values cT_1_1_87.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_87 [rM_1_3_199_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_199_87_0) (by decide))
private theorem hP_1_3_199_135 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_199.values cT_1_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_199 [rM_1_3_199_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_199_135_0) (by decide))
private theorem hP_1_3_199_183 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_199.values cT_1_1_183.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_224 h) hDir_1_3_199_183
private theorem hP_1_3_199_215 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_199.values cT_1_1_215.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_16 h) hDir_1_3_199_215
private theorem hP_1_3_215_7 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_215.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_7 [rM_1_3_215_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_215_7_0) (by decide))
private theorem hP_1_3_215_23 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_215.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_215 [rM_1_3_215_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_215_23_0) (by decide))
private theorem hP_1_3_215_87 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_215.values cT_1_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_215 [rM_1_3_215_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_215_87_0) (by decide))
private theorem hP_1_3_215_183 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_215.values cT_1_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_215 [rM_1_3_215_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_215_183_0) (by decide))
private theorem hP_1_3_231_7 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_231.values cT_1_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_7 [rM_1_3_231_7_0,rM_1_3_231_7_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_231_7_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_231_7_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_231_23 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_231.values cT_1_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_231 [rM_1_3_231_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_231_23_0) (by decide))
private theorem hP_1_3_231_55 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_231.values cT_1_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_231 [rM_1_3_231_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_231_55_0) (by decide))
private theorem hP_1_3_231_215 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_231.values cT_1_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_231 [rM_1_3_231_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_231_215_0) (by decide))
def sbB_1_3_7 : Nat → List Nat
  | 7 => bT_1_1_7.values
  | 23 => bT_1_1_23.values
  | 39 => bT_1_1_39.values
  | 55 => bT_1_1_55.values
  | 71 => bT_1_1_71.values
  | 87 => bT_1_1_87.values
  | 103 => bT_1_1_103.values
  | 119 => bT_1_1_119.values
  | 135 => bT_1_1_135.values
  | 151 => bT_1_1_151.values
  | 167 => bT_1_1_167.values
  | 183 => bT_1_1_183.values
  | 199 => bT_1_1_199.values
  | 215 => bT_1_1_215.values
  | 231 => bT_1_1_231.values
  | _ => []
def sbC_1_3_7 : Nat → List Nat
  | 7 => cT_1_1_7.values
  | 23 => cT_1_1_23.values
  | 55 => cT_1_1_55.values
  | 87 => cT_1_1_87.values
  | 135 => cT_1_1_135.values
  | 183 => cT_1_1_183.values
  | 215 => cT_1_1_215.values
  | _ => []
theorem hSB_1_3_7 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 7) (hc16 : c % 16 = 7) (hA : IsABand 1 3 (a % 240) a) (hb : b ∈ sbB_1_3_7 (b % 240)) (hc : c ∈ sbC_1_3_7 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 3) (B := sbB_1_3_7) (C := sbC_1_3_7) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_3_7
  split
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_7_7
    · exact hP_1_3_7_23
    · exact hP_1_3_7_55
    · exact hP_1_3_7_87
    · exact hP_1_3_7_135
    · exact hP_1_3_7_183
    · exact hP_1_3_7_215
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_23_7
    · exact hP_1_3_23_23
    · exact hP_1_3_23_55
    · exact hP_1_3_23_87
    · exact hP_1_3_23_135
    · exact hP_1_3_23_183
    · exact hP_1_3_23_215
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_39_7
    · exact hP_1_3_39_23
    · exact hP_1_3_39_55
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_39_215
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_55_7
    · exact hP_1_3_55_23
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_55_87
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_55_183
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_71_7
    · exact hP_1_3_71_23
    · exact hP_1_3_71_55
    · exact hP_1_3_71_87
    · exact hP_1_3_71_135
    · exact hP_1_3_71_183
    · exact hP_1_3_71_215
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_87_7
    · exact hP_1_3_87_23
    · exact hP_1_3_87_55
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_87_215
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_103_7
    · exact hP_1_3_103_23
    · exact hP_1_3_103_55
    · exact hP_1_3_103_87
    · exact hP_1_3_103_135
    · exact hP_1_3_103_183
    · exact hP_1_3_103_215
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_119_7
    · exact hP_1_3_119_23
    · exact hP_1_3_119_55
    · exact hP_1_3_119_87
    · exact hP_1_3_119_135
    · exact hP_1_3_119_183
    · exact hP_1_3_119_215
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_135_7
    · exact hP_1_3_135_23
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_151_7
    · exact hP_1_3_151_23
    · exact hP_1_3_151_55
    · exact hP_1_3_151_87
    · exact hP_1_3_151_135
    · exact hP_1_3_151_183
    · exact hP_1_3_151_215
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_167_7
    · exact hP_1_3_167_23
    · exact hP_1_3_167_55
    · exact hP_1_3_167_87
    · exact hP_1_3_167_135
    · exact hP_1_3_167_183
    · exact hP_1_3_167_215
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_183_7
    · exact hP_1_3_183_23
    · exact hP_1_3_183_55
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_183_215
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_199_7
    · exact hP_1_3_199_23
    · exact hP_1_3_199_55
    · exact hP_1_3_199_87
    · exact hP_1_3_199_135
    · exact hP_1_3_199_183
    · exact hP_1_3_199_215
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_215_7
    · exact hP_1_3_215_23
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_215_87
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_215_183
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_7
    split
    · exact hP_1_3_231_7
    · exact hP_1_3_231_23
    · exact hP_1_3_231_55
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_231_215
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
