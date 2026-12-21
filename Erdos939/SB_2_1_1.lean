module
public import Erdos939.ADefs
public import Erdos939.AWrap_2_2
public import Erdos939.BT_2_1_0
public import Erdos939.BT_2_1_10
public import Erdos939.BT_2_1_11
public import Erdos939.BT_2_1_12
public import Erdos939.BT_2_1_13
public import Erdos939.BT_2_1_14
public import Erdos939.BT_2_1_16
public import Erdos939.BT_2_1_18
public import Erdos939.BT_2_1_4
public import Erdos939.BT_2_1_6
public import Erdos939.BT_2_1_7
public import Erdos939.BT_2_1_8
public import Erdos939.BT_2_1_9
public import Erdos939.BmC_2_0_1
public import Erdos939.BmC_2_0_145
public import Erdos939.BmC_2_0_225
public import Erdos939.BmC_2_0_81
public import Erdos939.CT_2_0_0
public import Erdos939.CT_2_0_1
public import Erdos939.CT_2_0_2
public import Erdos939.Mp_F_336
public import Erdos939.Mp_F_337
public import Erdos939.Mp_F_338
public import Erdos939.Mp_F_339
public import Erdos939.Mp_F_340
public import Erdos939.Mp_F_341
public import Erdos939.Mp_F_342
public import Erdos939.Mp_F_343
public import Erdos939.Mp_F_344
public import Erdos939.Mp_F_345
public import Erdos939.Mp_F_346
public import Erdos939.Mp_F_347
public import Erdos939.Mp_F_348
public import Erdos939.Mp_F_349
public import Erdos939.Mp_F_350
public import Erdos939.Mp_F_351
public import Erdos939.Mp_F_352
public import Erdos939.Mp_F_353
public import Erdos939.Mp_F_354
public import Erdos939.Mp_F_355
public import Erdos939.Mp_F_356
public import Erdos939.Mp_F_357
public import Erdos939.Mp_F_358
public import Erdos939.Mp_F_359
public import Erdos939.Mp_F_360
public import Erdos939.Mp_F_361
public import Erdos939.Mp_F_362
public import Erdos939.Mp_F_363
public import Erdos939.Mp_F_364
public import Erdos939.Mp_F_365
public import Erdos939.Mp_F_366
public import Erdos939.Mp_F_367
public import Erdos939.Mp_F_368
public import Erdos939.Mp_F_369
public import Erdos939.Mp_F_370
public import Erdos939.Mp_F_371
public import Erdos939.Mp_F_372
public import Erdos939.Mp_F_373
public import Erdos939.Mp_F_374
public import Erdos939.Mp_F_375
public import Erdos939.Mp_F_376
public import Erdos939.Mp_F_377
public import Erdos939.Mp_F_378
public import Erdos939.Mp_F_379
public import Erdos939.Mp_F_380
public import Erdos939.Mp_F_381
public import Erdos939.Mp_F_382
public import Erdos939.Mp_F_383
public import Erdos939.Mp_F_384
public import Erdos939.Mp_F_385
public import Erdos939.Mp_F_386
public import Erdos939.Mp_F_387
public import Erdos939.Mp_F_388
public import Erdos939.Mp_F_389
public import Erdos939.Mp_F_390
public import Erdos939.Mp_F_391
public import Erdos939.Mp_F_392
public import Erdos939.Mp_F_393
public import Erdos939.Mp_F_394
public import Erdos939.Mp_F_395
public import Erdos939.Mp_F_396
public import Erdos939.Mp_F_397
public import Erdos939.Mp_F_398
public import Erdos939.Mp_F_399
public import Erdos939.Mp_F_400
public import Erdos939.Mp_F_401
public import Erdos939.Mp_F_402
public import Erdos939.Mp_F_403
public import Erdos939.Mp_F_404
public import Erdos939.Mp_F_405
public import Erdos939.Mp_F_406
public import Erdos939.Mp_F_407
public import Erdos939.Mp_F_408
public import Erdos939.Mp_F_409

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_2_1_1_1 : NoCoprimeDiff (IsABand 2 2 0) bT_2_1_1.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_0 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_1_1_0,rM_2_1_1_1_1,rM_2_1_1_1_2,rM_2_1_1_1_3,rM_2_1_1_1_4] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_1_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_1_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_1_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_1_1_3) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_1_1_4) (fun hc => False.elim (List.not_mem_nil hc))))))) (by decide))
private theorem hP_2_1_1_81 : NoCoprimeDiff (IsABand 2 2 80) bT_2_1_1.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_1_1_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_1_81_0) (by decide))
private theorem hP_2_1_1_145 : NoCoprimeDiff (IsABand 2 2 144) bT_2_1_1.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_1_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_1_145_0) (by decide))
private theorem hP_2_1_1_225 : NoCoprimeDiff (IsABand 2 2 224) bT_2_1_1.values cT_2_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_225 [rM_2_1_1_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_1_225_0) (by decide))
private theorem hP_2_1_17_1 : NoCoprimeDiff (IsABand 2 2 224) bT_2_1_17.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_17_1_0,rM_2_1_17_1_1,rM_2_1_17_1_2,rM_2_1_17_1_3,rM_2_1_17_1_4] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_17_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_17_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_17_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_17_1_3) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_17_1_4) (fun hc => False.elim (List.not_mem_nil hc))))))) (by decide))
private theorem hP_2_1_17_81 : NoCoprimeDiff (IsABand 2 2 64) bT_2_1_17.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_1_17_81_0,rM_2_1_17_81_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_17_81_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_17_81_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_2_1_17_145 : NoCoprimeDiff (IsABand 2 2 128) bT_2_1_17.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_17_145_0,rM_2_1_17_145_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_17_145_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_17_145_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_2_1_17_225 : NoCoprimeDiff (IsABand 2 2 208) bT_2_1_17.values cT_2_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_225 [rM_2_1_17_225_0,rM_2_1_17_225_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_17_225_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_17_225_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_2_1_33_1 : NoCoprimeDiff (IsABand 2 2 208) bT_2_1_33.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_33_1_0,rM_2_1_33_1_1,rM_2_1_33_1_2,rM_2_1_33_1_3,rM_2_1_33_1_4,rM_2_1_33_1_5,rM_2_1_33_1_6] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_33_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_33_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_33_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_33_1_3) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_33_1_4) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_33_1_5) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_33_1_6) (fun hc => False.elim (List.not_mem_nil hc))))))))) (by decide))
private theorem hP_2_1_33_145 : NoCoprimeDiff (IsABand 2 2 112) bT_2_1_33.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_33_145_0,rM_2_1_33_145_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_33_145_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_33_145_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_2_1_49_1 : NoCoprimeDiff (IsABand 2 2 192) bT_2_1_49.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_49_1_0,rM_2_1_49_1_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_49_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_49_1_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_2_1_49_81 : NoCoprimeDiff (IsABand 2 2 32) bT_2_1_49.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_1_49_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_49_81_0) (by decide))
private theorem hP_2_1_49_145 : NoCoprimeDiff (IsABand 2 2 96) bT_2_1_49.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_49_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_49_145_0) (by decide))
private theorem hP_2_1_49_225 : NoCoprimeDiff (IsABand 2 2 176) bT_2_1_49.values cT_2_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_225 [rM_2_1_49_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_49_225_0) (by decide))
private theorem hP_2_1_65_1 : NoCoprimeDiff (IsABand 2 2 176) bT_2_1_65.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_65_1_0,rM_2_1_65_1_1,rM_2_1_65_1_2,rM_2_1_65_1_3,rM_2_1_65_1_4] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_65_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_65_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_65_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_65_1_3) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_65_1_4) (fun hc => False.elim (List.not_mem_nil hc))))))) (by decide))
private theorem hP_2_1_65_81 : NoCoprimeDiff (IsABand 2 2 16) bT_2_1_65.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_1_65_81_0,rM_2_1_65_81_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_65_81_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_65_81_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_2_1_81_1 : NoCoprimeDiff (IsABand 2 2 160) bT_2_1_81.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_81_1_0,rM_2_1_81_1_1,rM_2_1_81_1_2,rM_2_1_81_1_3,rM_2_1_81_1_4,rM_2_1_81_1_5] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_81_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_81_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_81_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_81_1_3) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_81_1_4) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_81_1_5) (fun hc => False.elim (List.not_mem_nil hc)))))))) (by decide))
private theorem hP_2_1_81_145 : NoCoprimeDiff (IsABand 2 2 64) bT_2_1_81.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_81_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_81_145_0) (by decide))
private theorem hP_2_1_97_1 : NoCoprimeDiff (IsABand 2 2 144) bT_2_1_97.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_97_1_0,rM_2_1_97_1_1,rM_2_1_97_1_2,rM_2_1_97_1_3] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_97_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_97_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_97_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_97_1_3) (fun hc => False.elim (List.not_mem_nil hc)))))) (by decide))
private theorem hP_2_1_97_81 : NoCoprimeDiff (IsABand 2 2 224) bT_2_1_97.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_1_97_81_0,rM_2_1_97_81_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_97_81_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_97_81_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_2_1_97_145 : NoCoprimeDiff (IsABand 2 2 48) bT_2_1_97.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_97_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_97_145_0) (by decide))
private theorem hP_2_1_97_225 : NoCoprimeDiff (IsABand 2 2 128) bT_2_1_97.values cT_2_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_225 [rM_2_1_97_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_97_225_0) (by decide))
private theorem hP_2_1_113_1 : NoCoprimeDiff (IsABand 2 2 128) bT_2_1_113.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_113_1_0,rM_2_1_113_1_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_113_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_113_1_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_2_1_113_81 : NoCoprimeDiff (IsABand 2 2 208) bT_2_1_113.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_1_113_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_113_81_0) (by decide))
private theorem hP_2_1_113_145 : NoCoprimeDiff (IsABand 2 2 32) bT_2_1_113.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_113_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_113_145_0) (by decide))
private theorem hP_2_1_113_225 : NoCoprimeDiff (IsABand 2 2 112) bT_2_1_113.values cT_2_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_225 [rM_2_1_113_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_113_225_0) (by decide))
private theorem hP_2_1_129_1 : NoCoprimeDiff (IsABand 2 2 112) bT_2_1_129.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_129_1_0,rM_2_1_129_1_1,rM_2_1_129_1_2,rM_2_1_129_1_3] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_129_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_129_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_129_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_129_1_3) (fun hc => False.elim (List.not_mem_nil hc)))))) (by decide))
private theorem hP_2_1_129_145 : NoCoprimeDiff (IsABand 2 2 16) bT_2_1_129.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_129_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_129_145_0) (by decide))
private theorem hP_2_1_145_1 : NoCoprimeDiff (IsABand 2 2 96) bT_2_1_145.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_145_1_0,rM_2_1_145_1_1,rM_2_1_145_1_2,rM_2_1_145_1_3,rM_2_1_145_1_4,rM_2_1_145_1_5,rM_2_1_145_1_6] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_145_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_145_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_145_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_145_1_3) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_145_1_4) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_145_1_5) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_145_1_6) (fun hc => False.elim (List.not_mem_nil hc))))))))) (by decide))
private theorem hP_2_1_145_81 : NoCoprimeDiff (IsABand 2 2 176) bT_2_1_145.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_1_145_81_0,rM_2_1_145_81_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_145_81_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_145_81_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_2_1_161_1 : NoCoprimeDiff (IsABand 2 2 80) bT_2_1_161.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_161_1_0,rM_2_1_161_1_1,rM_2_1_161_1_2] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_161_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_161_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_161_1_2) (fun hc => False.elim (List.not_mem_nil hc))))) (by decide))
private theorem hP_2_1_161_81 : NoCoprimeDiff (IsABand 2 2 160) bT_2_1_161.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_1_161_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_161_81_0) (by decide))
private theorem hP_2_1_161_145 : NoCoprimeDiff (IsABand 2 2 224) bT_2_1_161.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_161_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_161_145_0) (by decide))
private theorem hP_2_1_161_225 : NoCoprimeDiff (IsABand 2 2 64) bT_2_1_161.values cT_2_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_225 [rM_2_1_161_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_161_225_0) (by decide))
private theorem hP_2_1_177_1 : NoCoprimeDiff (IsABand 2 2 64) bT_2_1_177.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_177_1_0,rM_2_1_177_1_1,rM_2_1_177_1_2,rM_2_1_177_1_3] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_177_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_177_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_177_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_177_1_3) (fun hc => False.elim (List.not_mem_nil hc)))))) (by decide))
private theorem hP_2_1_177_145 : NoCoprimeDiff (IsABand 2 2 208) bT_2_1_177.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_177_145_0,rM_2_1_177_145_1,rM_2_1_177_145_2] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_177_145_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_177_145_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_177_145_2) (fun hc => False.elim (List.not_mem_nil hc))))) (by decide))
private theorem hP_2_1_193_1 : NoCoprimeDiff (IsABand 2 2 48) bT_2_1_193.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_193_1_0,rM_2_1_193_1_1,rM_2_1_193_1_2,rM_2_1_193_1_3] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_193_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_193_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_193_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_193_1_3) (fun hc => False.elim (List.not_mem_nil hc)))))) (by decide))
private theorem hP_2_1_193_81 : NoCoprimeDiff (IsABand 2 2 128) bT_2_1_193.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_1_193_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_193_81_0) (by decide))
private theorem hP_2_1_193_145 : NoCoprimeDiff (IsABand 2 2 192) bT_2_1_193.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_193_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_193_145_0) (by decide))
private theorem hP_2_1_193_225 : NoCoprimeDiff (IsABand 2 2 32) bT_2_1_193.values cT_2_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_225 [rM_2_1_193_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_193_225_0) (by decide))
private theorem hP_2_1_209_1 : NoCoprimeDiff (IsABand 2 2 32) bT_2_1_209.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_209_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_209_1_0) (by decide))
private theorem hP_2_1_209_81 : NoCoprimeDiff (IsABand 2 2 112) bT_2_1_209.values cT_2_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_81 [rM_2_1_209_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_209_81_0) (by decide))
private theorem hP_2_1_209_145 : NoCoprimeDiff (IsABand 2 2 176) bT_2_1_209.values cT_2_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_145 [rM_2_1_209_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_209_145_0) (by decide))
private theorem hP_2_1_209_225 : NoCoprimeDiff (IsABand 2 2 16) bT_2_1_209.values cT_2_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_225 [rM_2_1_209_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_2_1_209_225_0) (by decide))
private theorem hP_2_1_225_1 : NoCoprimeDiff (IsABand 2 2 16) bT_2_1_225.values cT_2_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_2_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_2_0_1 [rM_2_1_225_1_0,rM_2_1_225_1_1,rM_2_1_225_1_2,rM_2_1_225_1_3,rM_2_1_225_1_4,rM_2_1_225_1_5] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_225_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_225_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_225_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_225_1_3) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_225_1_4) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_2_1_225_1_5) (fun hc => False.elim (List.not_mem_nil hc)))))))) (by decide))
def sbB_2_1_1 : Nat → List Nat
  | 1 => bT_2_1_1.values
  | 17 => bT_2_1_17.values
  | 33 => bT_2_1_33.values
  | 49 => bT_2_1_49.values
  | 65 => bT_2_1_65.values
  | 81 => bT_2_1_81.values
  | 97 => bT_2_1_97.values
  | 113 => bT_2_1_113.values
  | 129 => bT_2_1_129.values
  | 145 => bT_2_1_145.values
  | 161 => bT_2_1_161.values
  | 177 => bT_2_1_177.values
  | 193 => bT_2_1_193.values
  | 209 => bT_2_1_209.values
  | 225 => bT_2_1_225.values
  | _ => []
def sbC_2_1_1 : Nat → List Nat
  | 1 => cT_2_0_1.values
  | 81 => cT_2_0_81.values
  | 145 => cT_2_0_145.values
  | 225 => cT_2_0_225.values
  | _ => []
theorem hSB_2_1_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 2 2 (a % 240) a) (hb : b ∈ sbB_2_1_1 (b % 240)) (hc : c ∈ sbC_2_1_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 2 2) (B := sbB_2_1_1) (C := sbC_2_1_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_2_1_1
  split
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_1_1
    · exact hP_2_1_1_81
    · exact hP_2_1_1_145
    · exact hP_2_1_1_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_17_1
    · exact hP_2_1_17_81
    · exact hP_2_1_17_145
    · exact hP_2_1_17_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_33_1
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_2_1_33_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_49_1
    · exact hP_2_1_49_81
    · exact hP_2_1_49_145
    · exact hP_2_1_49_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_65_1
    · exact hP_2_1_65_81
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_81_1
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_2_1_81_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_97_1
    · exact hP_2_1_97_81
    · exact hP_2_1_97_145
    · exact hP_2_1_97_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_113_1
    · exact hP_2_1_113_81
    · exact hP_2_1_113_145
    · exact hP_2_1_113_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_129_1
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_2_1_129_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_145_1
    · exact hP_2_1_145_81
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_161_1
    · exact hP_2_1_161_81
    · exact hP_2_1_161_145
    · exact hP_2_1_161_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_177_1
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_2_1_177_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_193_1
    · exact hP_2_1_193_81
    · exact hP_2_1_193_145
    · exact hP_2_1_193_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_209_1
    · exact hP_2_1_209_81
    · exact hP_2_1_209_145
    · exact hP_2_1_209_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_2_1_1
    split
    · exact hP_2_1_225_1
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
