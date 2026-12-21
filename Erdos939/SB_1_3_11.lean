module
public import Erdos939.ADefs
public import Erdos939.AWrap_1_3
public import Erdos939.BT_1_1_10
public import Erdos939.BT_1_1_11
public import Erdos939.BT_1_1_12
public import Erdos939.BT_1_1_13
public import Erdos939.BT_1_1_14
public import Erdos939.BT_1_1_3
public import Erdos939.BT_1_1_4
public import Erdos939.BT_1_1_5
public import Erdos939.BT_1_1_6
public import Erdos939.BT_1_1_7
public import Erdos939.BT_1_1_8
public import Erdos939.BT_1_1_9
public import Erdos939.BmBP_77
public import Erdos939.BmBP_78
public import Erdos939.BmBP_81
public import Erdos939.BmBP_82
public import Erdos939.BmBP_84
public import Erdos939.BmBP_88
public import Erdos939.BmBP_89
public import Erdos939.BmBP_91
public import Erdos939.BmBP_93
public import Erdos939.BmB_1_1_11
public import Erdos939.BmB_1_1_123
public import Erdos939.BmB_1_1_155
public import Erdos939.BmB_1_1_171
public import Erdos939.BmB_1_1_27
public import Erdos939.BmB_1_1_75
public import Erdos939.BmCP_23
public import Erdos939.CT_1_1_0
public import Erdos939.Mp_F_259
public import Erdos939.Mp_F_263
public import Erdos939.Mp_F_268
public import Erdos939.Mp_F_284
public import Erdos939.Mp_F_289
public import Erdos939.Mp_F_292
public import Erdos939.Mp_F_298
public import Erdos939.Mp_F_310
public import Erdos939.Mp_F_319
public import Erdos939.Mp_F_320
public import Erdos939.Mp_R_242
public import Erdos939.Mp_R_243
public import Erdos939.Mp_R_248
public import Erdos939.Mp_R_250
public import Erdos939.Mp_R_251
public import Erdos939.Mp_R_254
public import Erdos939.Mp_R_256
public import Erdos939.Mp_R_257
public import Erdos939.Mp_R_258
public import Erdos939.Mp_R_260
public import Erdos939.Mp_R_264
public import Erdos939.Mp_R_265
public import Erdos939.Mp_R_269
public import Erdos939.Mp_R_270
public import Erdos939.Mp_R_273
public import Erdos939.Mp_R_277
public import Erdos939.Mp_R_278
public import Erdos939.Mp_R_279
public import Erdos939.Mp_R_280
public import Erdos939.Mp_R_285
public import Erdos939.Mp_R_286
public import Erdos939.Mp_R_288
public import Erdos939.Mp_R_290
public import Erdos939.Mp_R_293
public import Erdos939.Mp_R_300
public import Erdos939.Mp_R_302
public import Erdos939.Mp_R_303
public import Erdos939.Mp_R_305
public import Erdos939.Mp_R_307
public import Erdos939.Mp_R_311
public import Erdos939.Mp_R_314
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

private theorem hP_1_3_11_11 : NoCoprimeDiff (IsABand 1 3 0) bT_1_1_11.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_11 [rM_1_3_11_11_0,rM_1_3_11_11_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_11_11_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_11_11_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_11_27 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_11.values cT_1_1_27.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_11 [rM_1_3_11_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_11_27_0) (by decide))
private theorem hP_1_3_11_75 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_11.values cT_1_1_75.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_11 [rM_1_3_11_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_11_75_0) (by decide))
private theorem hP_1_3_11_155 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_11.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_11 [rM_1_3_11_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_11_155_0) (by decide))
private theorem hP_1_3_11_171 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_11.values cT_1_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_11 [rM_1_3_11_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_11_171_0) (by decide))
private theorem hP_1_3_27_11 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_27.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_27 [rM_1_3_27_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_27_11_0) (by decide))
private theorem hP_1_3_27_155 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_27.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_27 [rM_1_3_27_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_27_155_0) (by decide))
private theorem hP_1_3_43_11 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_43.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_43 [rM_1_3_43_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_43_11_0) (by decide))
private theorem hP_1_3_43_27 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_43.values cT_1_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_27 [rM_1_3_43_27_0,rM_1_3_43_27_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_43_27_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_43_27_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_43_75 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_43.values cT_1_1_75.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_43 [rM_1_3_43_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_43_75_0) (by decide))
private theorem hP_1_3_43_155 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_43.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_43 [rM_1_3_43_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_43_155_0) (by decide))
private theorem hP_1_3_43_171 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_43.values cT_1_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_43 [rM_1_3_43_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_43_171_0) (by decide))
private theorem hP_1_3_59_11 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_59.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_59 [rM_1_3_59_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_59_11_0) (by decide))
private theorem hP_1_3_59_27 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_59.values cT_1_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_27 [rM_1_3_59_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_59_27_0) (by decide))
private theorem hP_1_3_59_75 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_59.values cT_1_1_75.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_59 [rM_1_3_59_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_59_75_0) (by decide))
private theorem hP_1_3_59_155 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_59.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_59 [rM_1_3_59_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_59_155_0) (by decide))
private theorem hP_1_3_59_171 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_59.values cT_1_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_59 [rM_1_3_59_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_59_171_0) (by decide))
private theorem hP_1_3_75_11 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_75.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_75 [rM_1_3_75_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_75_11_0) (by decide))
private theorem hP_1_3_91_11 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_91.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_11 [rM_1_3_91_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_91_11_0) (by decide))
private theorem hP_1_3_91_27 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_91.values cT_1_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_27 [rM_1_3_91_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_91_27_0) (by decide))
private theorem hP_1_3_91_75 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_91.values cT_1_1_75.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_91 [rM_1_3_91_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_91_75_0) (by decide))
private theorem hP_1_3_91_155 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_91.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_91 [rM_1_3_91_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_91_155_0) (by decide))
private theorem hP_1_3_91_171 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_91.values cT_1_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_91 [rM_1_3_91_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_91_171_0) (by decide))
private theorem hP_1_3_107_11 : NoCoprimeDiff (IsABand 1 3 144) bT_1_1_107.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_11 [rM_1_3_107_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_107_11_0) (by decide))
private theorem hP_1_3_107_27 : NoCoprimeDiff (IsABand 1 3 160) bT_1_1_107.values cT_1_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_27 [rM_1_3_107_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_107_27_0) (by decide))
private theorem hP_1_3_107_75 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_107.values cT_1_1_75.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_107 [rM_1_3_107_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_107_75_0) (by decide))
private theorem hP_1_3_107_155 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_107.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_107 [rM_1_3_107_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_107_155_0) (by decide))
private theorem hP_1_3_107_171 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_107.values cT_1_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_107 [rM_1_3_107_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_107_171_0) (by decide))
private theorem hP_1_3_123_11 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_123.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_123 [rM_1_3_123_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_123_11_0) (by decide))
private theorem hP_1_3_123_155 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_123.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_123 [rM_1_3_123_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_123_155_0) (by decide))
private theorem hP_1_3_139_11 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_139.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_139 [rM_1_3_139_11_0,rM_1_3_139_11_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_139_11_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_139_11_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_139_27 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_139.values cT_1_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_27 [rM_1_3_139_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_139_27_0) (by decide))
private theorem hP_1_3_139_75 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_139.values cT_1_1_75.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_139 [rM_1_3_139_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_139_75_0) (by decide))
private theorem hP_1_3_139_155 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_139.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_139 [rM_1_3_139_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_139_155_0) (by decide))
private theorem hP_1_3_139_171 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_139.values cT_1_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_139 [rM_1_3_139_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_139_171_0) (by decide))
private theorem hP_1_3_155_11 : NoCoprimeDiff (IsABand 1 3 96) bT_1_1_155.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_155 [rM_1_3_155_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_155_11_0) (by decide))
private theorem hP_1_3_155_27 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_155.values cT_1_1_27.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_155 [rM_1_3_155_27_0,rM_1_3_155_27_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_155_27_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_3_155_27_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_3_155_171 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_155.values cT_1_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_155 [rM_1_3_155_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_155_171_0) (by decide))
private theorem hP_1_3_171_11 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_171.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_171 [rM_1_3_171_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_171_11_0) (by decide))
private theorem hP_1_3_171_155 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_171.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_171 [rM_1_3_171_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_171_155_0) (by decide))
private theorem hP_1_3_187_11 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_187.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_11 [rM_1_3_187_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_187_11_0) (by decide))
private theorem hP_1_3_187_27 : NoCoprimeDiff (IsABand 1 3 80) bT_1_1_187.values cT_1_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_27 [rM_1_3_187_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_187_27_0) (by decide))
private theorem hP_1_3_187_75 : NoCoprimeDiff (IsABand 1 3 128) bT_1_1_187.values cT_1_1_75.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_187 [rM_1_3_187_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_187_75_0) (by decide))
private theorem hP_1_3_187_155 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_187.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_187 [rM_1_3_187_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_187_155_0) (by decide))
private theorem hP_1_3_187_171 : NoCoprimeDiff (IsABand 1 3 224) bT_1_1_187.values cT_1_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_187 [rM_1_3_187_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_187_171_0) (by decide))
private theorem hP_1_3_203_11 : NoCoprimeDiff (IsABand 1 3 48) bT_1_1_203.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_11 [rM_1_3_203_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_203_11_0) (by decide))
private theorem hP_1_3_203_27 : NoCoprimeDiff (IsABand 1 3 64) bT_1_1_203.values cT_1_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_1_27 [rM_1_3_203_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_203_27_0) (by decide))
private theorem hP_1_3_203_75 : NoCoprimeDiff (IsABand 1 3 112) bT_1_1_203.values cT_1_1_75.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_203 [rM_1_3_203_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_203_75_0) (by decide))
private theorem hP_1_3_203_155 : NoCoprimeDiff (IsABand 1 3 192) bT_1_1_203.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_203 [rM_1_3_203_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_203_155_0) (by decide))
private theorem hP_1_3_203_171 : NoCoprimeDiff (IsABand 1 3 208) bT_1_1_203.values cT_1_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_203 [rM_1_3_203_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_203_171_0) (by decide))
private theorem hP_1_3_219_11 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_219.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_219 [rM_1_3_219_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_219_11_0) (by decide))
private theorem hP_1_3_219_155 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_219.values cT_1_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_219 [rM_1_3_219_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_219_155_0) (by decide))
private theorem hP_1_3_235_11 : NoCoprimeDiff (IsABand 1 3 16) bT_1_1_235.values cT_1_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_235 [rM_1_3_235_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_235_11_0) (by decide))
private theorem hP_1_3_235_27 : NoCoprimeDiff (IsABand 1 3 32) bT_1_1_235.values cT_1_1_27.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_235 [rM_1_3_235_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_235_27_0) (by decide))
private theorem hP_1_3_235_171 : NoCoprimeDiff (IsABand 1 3 176) bT_1_1_235.values cT_1_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_1_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_1_1_235 [rM_1_3_235_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_3_235_171_0) (by decide))
def sbB_1_3_11 : Nat → List Nat
  | 11 => bT_1_1_11.values
  | 27 => bT_1_1_27.values
  | 43 => bT_1_1_43.values
  | 59 => bT_1_1_59.values
  | 75 => bT_1_1_75.values
  | 91 => bT_1_1_91.values
  | 107 => bT_1_1_107.values
  | 123 => bT_1_1_123.values
  | 139 => bT_1_1_139.values
  | 155 => bT_1_1_155.values
  | 171 => bT_1_1_171.values
  | 187 => bT_1_1_187.values
  | 203 => bT_1_1_203.values
  | 219 => bT_1_1_219.values
  | 235 => bT_1_1_235.values
  | _ => []
def sbC_1_3_11 : Nat → List Nat
  | 11 => cT_1_1_11.values
  | 27 => cT_1_1_27.values
  | 75 => cT_1_1_75.values
  | 155 => cT_1_1_155.values
  | 171 => cT_1_1_171.values
  | _ => []
theorem hSB_1_3_11 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 11) (hc16 : c % 16 = 11) (hA : IsABand 1 3 (a % 240) a) (hb : b ∈ sbB_1_3_11 (b % 240)) (hc : c ∈ sbC_1_3_11 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 3) (B := sbB_1_3_11) (C := sbC_1_3_11) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_3_11
  split
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_11_11
    · exact hP_1_3_11_27
    · exact hP_1_3_11_75
    · exact hP_1_3_11_155
    · exact hP_1_3_11_171
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_27_11
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_27_155
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_43_11
    · exact hP_1_3_43_27
    · exact hP_1_3_43_75
    · exact hP_1_3_43_155
    · exact hP_1_3_43_171
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_59_11
    · exact hP_1_3_59_27
    · exact hP_1_3_59_75
    · exact hP_1_3_59_155
    · exact hP_1_3_59_171
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_75_11
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_91_11
    · exact hP_1_3_91_27
    · exact hP_1_3_91_75
    · exact hP_1_3_91_155
    · exact hP_1_3_91_171
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_107_11
    · exact hP_1_3_107_27
    · exact hP_1_3_107_75
    · exact hP_1_3_107_155
    · exact hP_1_3_107_171
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_123_11
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_123_155
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_139_11
    · exact hP_1_3_139_27
    · exact hP_1_3_139_75
    · exact hP_1_3_139_155
    · exact hP_1_3_139_171
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_155_11
    · exact hP_1_3_155_27
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_155_171
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_171_11
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_171_155
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_187_11
    · exact hP_1_3_187_27
    · exact hP_1_3_187_75
    · exact hP_1_3_187_155
    · exact hP_1_3_187_171
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_203_11
    · exact hP_1_3_203_27
    · exact hP_1_3_203_75
    · exact hP_1_3_203_155
    · exact hP_1_3_203_171
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_219_11
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_3_219_155
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_3_11
    split
    · exact hP_1_3_235_11
    · exact hP_1_3_235_27
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_1_3_235_171
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
