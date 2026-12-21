module
public import Erdos939.ADefs
public import Erdos939.AWrap_1_3
public import Erdos939.BT_1_1_1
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
public import Erdos939.BmBP_75
public import Erdos939.BmBP_79
public import Erdos939.BmBP_80
public import Erdos939.BmBP_82
public import Erdos939.BmBP_83
public import Erdos939.BmBP_86
public import Erdos939.BmBP_87
public import Erdos939.BmBP_90
public import Erdos939.BmBP_92
public import Erdos939.BmB_1_1_147
public import Erdos939.BmB_1_1_195
public import Erdos939.BmB_1_1_3
public import Erdos939.BmB_1_1_35
public import Erdos939.BmB_1_1_51
public import Erdos939.BmB_1_1_99
public import Erdos939.BmCP_24
public import Erdos939.BmC_1_1_3
public import Erdos939.CT_1_1_0
public import Erdos939.CT_1_1_1
public import Erdos939.Dir_30
public import Erdos939.Dir_31
public import Erdos939.Mp_F_245
public import Erdos939.Mp_F_252
public import Erdos939.Mp_F_262
public import Erdos939.Mp_F_263
public import Erdos939.Mp_F_268
public import Erdos939.Mp_F_275
public import Erdos939.Mp_F_276
public import Erdos939.Mp_F_282
public import Erdos939.Mp_F_283
public import Erdos939.Mp_F_292
public import Erdos939.Mp_F_296
public import Erdos939.Mp_F_297
public import Erdos939.Mp_F_308
public import Erdos939.Mp_F_309
public import Erdos939.Mp_F_310
public import Erdos939.Mp_F_317
public import Erdos939.Mp_F_320
public import Erdos939.Mp_R_243
public import Erdos939.Mp_R_244
public import Erdos939.Mp_R_247
public import Erdos939.Mp_R_249
public import Erdos939.Mp_R_255
public import Erdos939.Mp_R_258
public import Erdos939.Mp_R_260
public import Erdos939.Mp_R_261
public import Erdos939.Mp_R_264
public import Erdos939.Mp_R_267
public import Erdos939.Mp_R_269
public import Erdos939.Mp_R_270
public import Erdos939.Mp_R_273
public import Erdos939.Mp_R_274
public import Erdos939.Mp_R_277
public import Erdos939.Mp_R_279
public import Erdos939.Mp_R_287
public import Erdos939.Mp_R_288
public import Erdos939.Mp_R_291
public import Erdos939.Mp_R_294
public import Erdos939.Mp_R_295
public import Erdos939.Mp_R_301
public import Erdos939.Mp_R_302
public import Erdos939.Mp_R_306
public import Erdos939.Mp_R_312
public import Erdos939.Mp_R_314
public import Erdos939.Mp_R_321
public import Erdos939.Mp_R_323
public import Erdos939.Mp_R_324

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_1_3_3_19 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_3.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_3 [rM_1_3_3_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_3_19_0) (by decide))
private theorem hP_1_3_3_115 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_3.values cT_1_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_3 [rM_1_3_3_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_3_115_0) (by decide))
private theorem hP_1_3_19_3 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_19.values cT_1_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_3 [rM_1_3_19_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_19_3_0) (by decide))
private theorem hP_1_3_19_19 : NoCoprimeDiff (IsABand 1 3 0) bT_1_1_19.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_19 [rM_1_3_19_19_0,rM_1_3_19_19_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_19_19_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_19_19_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_19_99 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_19.values cT_1_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_19 [rM_1_3_19_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_19_99_0) (by decide))
private theorem hP_1_3_19_115 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_19.values cT_1_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_19 [rM_1_3_19_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_19_115_0) (by decide))
private theorem hP_1_3_19_195 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_19.values cT_1_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_195 [rM_1_3_19_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_19_195_0) (by decide))
private theorem hP_1_3_35_3 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_35.values cT_1_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_3 [rM_1_3_35_3_0,rM_1_3_35_3_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_35_3_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_35_3_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_35_19 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_35.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_35 [rM_1_3_35_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_35_19_0) (by decide))
private theorem hP_1_3_35_99 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_35.values cT_1_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_35 [rM_1_3_35_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_35_99_0) (by decide))
private theorem hP_1_3_51_19 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_51.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_51 [rM_1_3_51_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_51_19_0) (by decide))
private theorem hP_1_3_51_115 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_51.values cT_1_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_51 [rM_1_3_51_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_51_115_0) (by decide))
private theorem hP_1_3_67_3 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_67.values cT_1_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_3 [rM_1_3_67_3_0,rM_1_3_67_3_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_67_3_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_67_3_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_67_19 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_67.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_67 [rM_1_3_67_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_67_19_0) (by decide))
private theorem hP_1_3_67_99 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_67.values cT_1_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_67 [rM_1_3_67_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_67_99_0) (by decide))
private theorem hP_1_3_67_115 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_67.values cT_1_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_67 [rM_1_3_67_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_67_115_0) (by decide))
private theorem hP_1_3_67_195 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_67.values cT_1_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_195 [rM_1_3_67_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_67_195_0) (by decide))
private theorem hP_1_3_83_3 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_83.values cT_1_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_3 [rM_1_3_83_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_83_3_0) (by decide))
private theorem hP_1_3_83_19 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_83.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_83 [rM_1_3_83_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_83_19_0) (by decide))
private theorem hP_1_3_83_99 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_83.values cT_1_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_83 [rM_1_3_83_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_83_99_0) (by decide))
private theorem hP_1_3_83_115 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_83.values cT_1_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_83 [rM_1_3_83_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_83_115_0) (by decide))
private theorem hP_1_3_83_195 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_83.values cT_1_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_195 [rM_1_3_83_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_83_195_0) (by decide))
private theorem hP_1_3_99_19 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_99.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_99 [rM_1_3_99_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_99_19_0) (by decide))
private theorem hP_1_3_99_115 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_99.values cT_1_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_99 [rM_1_3_99_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_99_115_0) (by decide))
private theorem hP_1_3_115_3 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_115.values cT_1_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_3 [rM_1_3_115_3_0,rM_1_3_115_3_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_115_3_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_115_3_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_115_19 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_115.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_115 [rM_1_3_115_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_115_19_0) (by decide))
private theorem hP_1_3_115_99 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_115.values cT_1_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_115 [rM_1_3_115_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_115_99_0) (by decide))
private theorem hP_1_3_131_3 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_131.values cT_1_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_3 [rM_1_3_131_3_0,rM_1_3_131_3_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_131_3_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_131_3_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_131_19 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_131.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_131 [rM_1_3_131_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_131_19_0) (by decide))
private theorem hP_1_3_131_99 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_131.values cT_1_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_131 [rM_1_3_131_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_131_99_0) (by decide))
private theorem hP_1_3_131_115 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_131.values cT_1_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_131 [rM_1_3_131_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_131_115_0) (by decide))
private theorem hP_1_3_131_195 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_131.values cT_1_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_195 [rM_1_3_131_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_131_195_0) (by decide))
private theorem hP_1_3_147_19 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_147.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_147 [rM_1_3_147_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_147_19_0) (by decide))
private theorem hP_1_3_147_115 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_147.values cT_1_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_147 [rM_1_3_147_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_147_115_0) (by decide))
private theorem hP_1_3_163_3 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_163.values cT_1_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_3 [rM_1_3_163_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_163_3_0) (by decide))
private theorem hP_1_3_163_19 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_163.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_163 [rM_1_3_163_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_163_19_0) (by decide))
private theorem hP_1_3_163_99 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_163.values cT_1_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_163 [rM_1_3_163_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_163_99_0) (by decide))
private theorem hP_1_3_163_115 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_163.values cT_1_1_115.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_192 h) hDir_1_3_163_115
private theorem hP_1_3_163_195 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_163.values cT_1_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_195 [rM_1_3_163_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_163_195_0) (by decide))
private theorem hP_1_3_179_3 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_179.values cT_1_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_3 [rM_1_3_179_3_0,rM_1_3_179_3_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_179_3_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_179_3_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_179_19 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_179.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_179 [rM_1_3_179_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_179_19_0) (by decide))
private theorem hP_1_3_179_99 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_179.values cT_1_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_179 [rM_1_3_179_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_179_99_0) (by decide))
private theorem hP_1_3_179_115 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_179.values cT_1_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_179 [rM_1_3_179_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_179_115_0) (by decide))
private theorem hP_1_3_179_195 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_179.values cT_1_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_195 [rM_1_3_179_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_179_195_0) (by decide))
private theorem hP_1_3_195_19 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_195.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_195 [rM_1_3_195_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_195_19_0) (by decide))
private theorem hP_1_3_211_3 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_211.values cT_1_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_3 [rM_1_3_211_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_211_3_0) (by decide))
private theorem hP_1_3_211_19 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_211.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_211 [rM_1_3_211_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_211_19_0) (by decide))
private theorem hP_1_3_211_99 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_211.values cT_1_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_211 [rM_1_3_211_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_211_99_0) (by decide))
private theorem hP_1_3_211_115 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_211.values cT_1_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_211 [rM_1_3_211_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_211_115_0) (by decide))
private theorem hP_1_3_211_195 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_211.values cT_1_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_195 [rM_1_3_211_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_211_195_0) (by decide))
private theorem hP_1_3_227_3 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_227.values cT_1_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_3 [rM_1_3_227_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_227_3_0) (by decide))
private theorem hP_1_3_227_19 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_227.values cT_1_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_227 [rM_1_3_227_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_227_19_0) (by decide))
private theorem hP_1_3_227_99 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_227.values cT_1_1_99.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_112 h) hDir_1_3_227_99
private theorem hP_1_3_227_115 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_227.values cT_1_1_115.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_1_3_128 h) hDir_1_3_227_115
private theorem hP_1_3_227_195 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_227.values cT_1_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_195 [rM_1_3_227_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_227_195_0) (by decide))
def sbB_1_3_3 : Nat → List Nat
  | 3 => bT_1_1_3.values
  | 19 => bT_1_1_19.values
  | 35 => bT_1_1_35.values
  | 51 => bT_1_1_51.values
  | 67 => bT_1_1_67.values
  | 83 => bT_1_1_83.values
  | 99 => bT_1_1_99.values
  | 115 => bT_1_1_115.values
  | 131 => bT_1_1_131.values
  | 147 => bT_1_1_147.values
  | 163 => bT_1_1_163.values
  | 179 => bT_1_1_179.values
  | 195 => bT_1_1_195.values
  | 211 => bT_1_1_211.values
  | 227 => bT_1_1_227.values
  | _ => []
def sbC_1_3_3 : Nat → List Nat
  | 3 => cT_1_1_3.values
  | 19 => cT_1_1_19.values
  | 99 => cT_1_1_99.values
  | 115 => cT_1_1_115.values
  | 195 => cT_1_1_195.values
  | _ => []
theorem hSB_1_3_3 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 3) (hc16 : c % 16 = 3) (hA : IsABand 1 3 (a % 240) a) (hb : b ∈ sbB_1_3_3 (b % 240)) (hc : c ∈ sbC_1_3_3 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 3) (B := sbB_1_3_3) (C := sbC_1_3_3) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_3_3
  split
  · unfold sbC_1_3_3
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_3_19
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_3_115
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact hP_1_3_19_3
    · exact hP_1_3_19_19
    · exact hP_1_3_19_99
    · exact hP_1_3_19_115
    · exact hP_1_3_19_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact hP_1_3_35_3
    · exact hP_1_3_35_19
    · exact hP_1_3_35_99
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_51_19
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_51_115
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact hP_1_3_67_3
    · exact hP_1_3_67_19
    · exact hP_1_3_67_99
    · exact hP_1_3_67_115
    · exact hP_1_3_67_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact hP_1_3_83_3
    · exact hP_1_3_83_19
    · exact hP_1_3_83_99
    · exact hP_1_3_83_115
    · exact hP_1_3_83_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_99_19
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_99_115
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact hP_1_3_115_3
    · exact hP_1_3_115_19
    · exact hP_1_3_115_99
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact hP_1_3_131_3
    · exact hP_1_3_131_19
    · exact hP_1_3_131_99
    · exact hP_1_3_131_115
    · exact hP_1_3_131_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_147_19
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_147_115
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact hP_1_3_163_3
    · exact hP_1_3_163_19
    · exact hP_1_3_163_99
    · exact hP_1_3_163_115
    · exact hP_1_3_163_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact hP_1_3_179_3
    · exact hP_1_3_179_19
    · exact hP_1_3_179_99
    · exact hP_1_3_179_115
    · exact hP_1_3_179_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_195_19
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact hP_1_3_211_3
    · exact hP_1_3_211_19
    · exact hP_1_3_211_99
    · exact hP_1_3_211_115
    · exact hP_1_3_211_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_3
    split
    · exact hP_1_3_227_3
    · exact hP_1_3_227_19
    · exact hP_1_3_227_99
    · exact hP_1_3_227_115
    · exact hP_1_3_227_195
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
