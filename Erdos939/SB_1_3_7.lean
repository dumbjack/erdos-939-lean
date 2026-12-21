module
public import Erdos939.ADefs
public import Erdos939.AWrap_1_3
public import Erdos939.BT_1_1_10
public import Erdos939.BT_1_1_11
public import Erdos939.BT_1_1_12
public import Erdos939.BT_1_1_13
public import Erdos939.BT_1_1_14
public import Erdos939.BT_1_1_2
public import Erdos939.BT_1_1_4
public import Erdos939.BT_1_1_5
public import Erdos939.BT_1_1_6
public import Erdos939.BT_1_1_7
public import Erdos939.BT_1_1_8
public import Erdos939.BT_1_1_9
public import Erdos939.BmBP_76
public import Erdos939.BmBP_79
public import Erdos939.BmBP_83
public import Erdos939.BmBP_85
public import Erdos939.BmBP_87
public import Erdos939.BmBP_89
public import Erdos939.BmBP_90
public import Erdos939.BmBP_92
public import Erdos939.BmB_1_1_103
public import Erdos939.BmB_1_1_135
public import Erdos939.BmB_1_1_183
public import Erdos939.BmB_1_1_39
public import Erdos939.BmB_1_1_55
public import Erdos939.BmB_1_1_7
public import Erdos939.BmB_1_1_87
public import Erdos939.BmCP_22
public import Erdos939.BmCP_24
public import Erdos939.CT_1_1_0
public import Erdos939.CT_1_1_1
public import Erdos939.Dir_28
public import Erdos939.Dir_29
public import Erdos939.Dir_30
public import Erdos939.Dir_31
public import Erdos939.Mp_F_245
public import Erdos939.Mp_F_246
public import Erdos939.Mp_F_253
public import Erdos939.Mp_F_259
public import Erdos939.Mp_F_268
public import Erdos939.Mp_F_272
public import Erdos939.Mp_F_284
public import Erdos939.Mp_F_298
public import Erdos939.Mp_F_310
public import Erdos939.Mp_F_319
public import Erdos939.Mp_R_240
public import Erdos939.Mp_R_241
public import Erdos939.Mp_R_242
public import Erdos939.Mp_R_244
public import Erdos939.Mp_R_247
public import Erdos939.Mp_R_248
public import Erdos939.Mp_R_249
public import Erdos939.Mp_R_254
public import Erdos939.Mp_R_255
public import Erdos939.Mp_R_256
public import Erdos939.Mp_R_257
public import Erdos939.Mp_R_258
public import Erdos939.Mp_R_260
public import Erdos939.Mp_R_261
public import Erdos939.Mp_R_264
public import Erdos939.Mp_R_265
public import Erdos939.Mp_R_266
public import Erdos939.Mp_R_267
public import Erdos939.Mp_R_269
public import Erdos939.Mp_R_270
public import Erdos939.Mp_R_271
public import Erdos939.Mp_R_274
public import Erdos939.Mp_R_277
public import Erdos939.Mp_R_278
public import Erdos939.Mp_R_279
public import Erdos939.Mp_R_280
public import Erdos939.Mp_R_285
public import Erdos939.Mp_R_286
public import Erdos939.Mp_R_287
public import Erdos939.Mp_R_288
public import Erdos939.Mp_R_290
public import Erdos939.Mp_R_291
public import Erdos939.Mp_R_293
public import Erdos939.Mp_R_294
public import Erdos939.Mp_R_295
public import Erdos939.Mp_R_300
public import Erdos939.Mp_R_301
public import Erdos939.Mp_R_303
public import Erdos939.Mp_R_305
public import Erdos939.Mp_R_306
public import Erdos939.Mp_R_311
public import Erdos939.Mp_R_313
public import Erdos939.Mp_R_315
public import Erdos939.Mp_R_322
public import Erdos939.Mp_R_323
public import Erdos939.Mp_R_324
public import Erdos939.Mp_R_325

@[expose] public section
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
