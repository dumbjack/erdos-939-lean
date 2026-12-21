module
public import Erdos939.ADefs
public import Erdos939.AWrap_0_2
public import Erdos939.BT_0_1_0
public import Erdos939.BT_0_1_1
public import Erdos939.BT_0_1_2
public import Erdos939.BT_0_1_3
public import Erdos939.BT_0_1_4
public import Erdos939.BT_0_1_5
public import Erdos939.BmBP_58
public import Erdos939.BmBP_64
public import Erdos939.BmBP_68
public import Erdos939.BmBP_71
public import Erdos939.BmCP_15
public import Erdos939.CT_0_0_0
public import Erdos939.CT_0_0_1
public import Erdos939.Dir_1
public import Erdos939.Dir_2
public import Erdos939.Dir_3
public import Erdos939.Mp_F_18
public import Erdos939.Mp_F_19
public import Erdos939.Mp_F_22
public import Erdos939.Mp_F_23
public import Erdos939.Mp_F_27
public import Erdos939.Mp_F_29
public import Erdos939.Mp_F_30
public import Erdos939.Mp_F_33
public import Erdos939.Mp_F_35
public import Erdos939.Mp_F_37
public import Erdos939.Mp_F_38
public import Erdos939.Mp_F_41
public import Erdos939.Mp_F_42
public import Erdos939.Mp_F_45
public import Erdos939.Mp_F_47
public import Erdos939.Mp_F_49
public import Erdos939.Mp_F_53
public import Erdos939.Mp_F_55
public import Erdos939.Mp_F_56
public import Erdos939.Mp_F_58
public import Erdos939.Mp_R_20
public import Erdos939.Mp_R_31
public import Erdos939.Mp_R_51
public import Erdos939.Mp_R_57

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_1_9_25 : NoCoprimeDiff (IsABand 0 2 16) bT_0_1_9.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_9_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_9_25_0) (by decide))
private theorem hP_0_1_9_121 : NoCoprimeDiff (IsABand 0 2 112) bT_0_1_9.values cT_0_0_121.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_112 h) hDir_0_1_9_121
private theorem hP_0_1_25_9 : NoCoprimeDiff (IsABand 0 2 224) bT_0_1_25.values cT_0_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_9 [rM_0_1_25_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_25_9_0) (by decide))
private theorem hP_0_1_25_121 : NoCoprimeDiff (IsABand 0 2 96) bT_0_1_25.values cT_0_0_121.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_96 h) hDir_0_1_25_121
private theorem hP_0_1_25_201 : NoCoprimeDiff (IsABand 0 2 176) bT_0_1_25.values cT_0_0_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_176 h) hDir_0_1_25_201
private theorem hP_0_1_41_9 : NoCoprimeDiff (IsABand 0 2 208) bT_0_1_41.values cT_0_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_9 [rM_0_1_41_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_41_9_0) (by decide))
private theorem hP_0_1_41_25 : NoCoprimeDiff (IsABand 0 2 224) bT_0_1_41.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_41_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_41_25_0) (by decide))
private theorem hP_0_1_41_105 : NoCoprimeDiff (IsABand 0 2 64) bT_0_1_41.values cT_0_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_105 [rM_0_1_41_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_41_105_0) (by decide))
private theorem hP_0_1_41_121 : NoCoprimeDiff (IsABand 0 2 80) bT_0_1_41.values cT_0_0_121.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_80 h) hDir_0_1_41_121
private theorem hP_0_1_41_201 : NoCoprimeDiff (IsABand 0 2 160) bT_0_1_41.values cT_0_0_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_160 h) hDir_0_1_41_201
private theorem hP_0_1_57_25 : NoCoprimeDiff (IsABand 0 2 208) bT_0_1_57.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_57_25_0,rM_0_1_57_25_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_0_1_57_25_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_0_1_57_25_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_0_1_57_121 : NoCoprimeDiff (IsABand 0 2 64) bT_0_1_57.values cT_0_0_121.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_57 [rM_0_1_57_121_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_57_121_0) (by decide))
private theorem hP_0_1_73_9 : NoCoprimeDiff (IsABand 0 2 176) bT_0_1_73.values cT_0_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_9 [rM_0_1_73_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_73_9_0) (by decide))
private theorem hP_0_1_73_25 : NoCoprimeDiff (IsABand 0 2 192) bT_0_1_73.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_73_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_73_25_0) (by decide))
private theorem hP_0_1_73_105 : NoCoprimeDiff (IsABand 0 2 32) bT_0_1_73.values cT_0_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_105 [rM_0_1_73_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_73_105_0) (by decide))
private theorem hP_0_1_73_121 : NoCoprimeDiff (IsABand 0 2 48) bT_0_1_73.values cT_0_0_121.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_48 h) hDir_0_1_73_121
private theorem hP_0_1_73_201 : NoCoprimeDiff (IsABand 0 2 128) bT_0_1_73.values cT_0_0_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_128 h) hDir_0_1_73_201
private theorem hP_0_1_89_9 : NoCoprimeDiff (IsABand 0 2 160) bT_0_1_89.values cT_0_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_9 [rM_0_1_89_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_89_9_0) (by decide))
private theorem hP_0_1_89_25 : NoCoprimeDiff (IsABand 0 2 176) bT_0_1_89.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_89_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_89_25_0) (by decide))
private theorem hP_0_1_89_105 : NoCoprimeDiff (IsABand 0 2 16) bT_0_1_89.values cT_0_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_105 [rM_0_1_89_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_89_105_0) (by decide))
private theorem hP_0_1_89_121 : NoCoprimeDiff (IsABand 0 2 32) bT_0_1_89.values cT_0_0_121.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_32 h) hDir_0_1_89_121
private theorem hP_0_1_89_201 : NoCoprimeDiff (IsABand 0 2 112) bT_0_1_89.values cT_0_0_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_112 h) hDir_0_1_89_201
private theorem hP_0_1_105_121 : NoCoprimeDiff (IsABand 0 2 16) bT_0_1_105.values cT_0_0_121.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_105 [rM_0_1_105_121_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_105_121_0) (by decide))
private theorem hP_0_1_121_9 : NoCoprimeDiff (IsABand 0 2 128) bT_0_1_121.values cT_0_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_9 [rM_0_1_121_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_121_9_0) (by decide))
private theorem hP_0_1_121_25 : NoCoprimeDiff (IsABand 0 2 144) bT_0_1_121.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_121_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_121_25_0) (by decide))
private theorem hP_0_1_121_105 : NoCoprimeDiff (IsABand 0 2 224) bT_0_1_121.values cT_0_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_105 [rM_0_1_121_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_121_105_0) (by decide))
private theorem hP_0_1_121_121 : NoCoprimeDiff (IsABand 0 2 0) bT_0_1_121.values cT_0_0_121.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_0 h) hDir_0_1_121_121
private theorem hP_0_1_121_201 : NoCoprimeDiff (IsABand 0 2 80) bT_0_1_121.values cT_0_0_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_80 h) hDir_0_1_121_201
private theorem hP_0_1_137_9 : NoCoprimeDiff (IsABand 0 2 112) bT_0_1_137.values cT_0_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_9 [rM_0_1_137_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_137_9_0) (by decide))
private theorem hP_0_1_137_25 : NoCoprimeDiff (IsABand 0 2 128) bT_0_1_137.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_137_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_137_25_0) (by decide))
private theorem hP_0_1_137_105 : NoCoprimeDiff (IsABand 0 2 208) bT_0_1_137.values cT_0_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_105 [rM_0_1_137_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_137_105_0) (by decide))
private theorem hP_0_1_137_121 : NoCoprimeDiff (IsABand 0 2 224) bT_0_1_137.values cT_0_0_121.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_224 h) hDir_0_1_137_121
private theorem hP_0_1_137_201 : NoCoprimeDiff (IsABand 0 2 64) bT_0_1_137.values cT_0_0_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_64 h) hDir_0_1_137_201
private theorem hP_0_1_153_25 : NoCoprimeDiff (IsABand 0 2 112) bT_0_1_153.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_153_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_153_25_0) (by decide))
private theorem hP_0_1_153_121 : NoCoprimeDiff (IsABand 0 2 208) bT_0_1_153.values cT_0_0_121.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_153 [rM_0_1_153_121_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_153_121_0) (by decide))
private theorem hP_0_1_169_9 : NoCoprimeDiff (IsABand 0 2 80) bT_0_1_169.values cT_0_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_9 [rM_0_1_169_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_169_9_0) (by decide))
private theorem hP_0_1_169_25 : NoCoprimeDiff (IsABand 0 2 96) bT_0_1_169.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_169_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_169_25_0) (by decide))
private theorem hP_0_1_169_105 : NoCoprimeDiff (IsABand 0 2 176) bT_0_1_169.values cT_0_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_105 [rM_0_1_169_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_169_105_0) (by decide))
private theorem hP_0_1_169_121 : NoCoprimeDiff (IsABand 0 2 192) bT_0_1_169.values cT_0_0_121.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_192 h) hDir_0_1_169_121
private theorem hP_0_1_169_201 : NoCoprimeDiff (IsABand 0 2 32) bT_0_1_169.values cT_0_0_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_32 h) hDir_0_1_169_201
private theorem hP_0_1_185_9 : NoCoprimeDiff (IsABand 0 2 64) bT_0_1_185.values cT_0_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_9 [rM_0_1_185_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_185_9_0) (by decide))
private theorem hP_0_1_185_121 : NoCoprimeDiff (IsABand 0 2 176) bT_0_1_185.values cT_0_0_121.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_185 [rM_0_1_185_121_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_185_121_0) (by decide))
private theorem hP_0_1_185_201 : NoCoprimeDiff (IsABand 0 2 16) bT_0_1_185.values cT_0_0_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_16 h) hDir_0_1_185_201
private theorem hP_0_1_201_25 : NoCoprimeDiff (IsABand 0 2 64) bT_0_1_201.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_201_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_201_25_0) (by decide))
private theorem hP_0_1_201_121 : NoCoprimeDiff (IsABand 0 2 160) bT_0_1_201.values cT_0_0_121.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_160 h) hDir_0_1_201_121
private theorem hP_0_1_217_9 : NoCoprimeDiff (IsABand 0 2 32) bT_0_1_217.values cT_0_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_9 [rM_0_1_217_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_217_9_0) (by decide))
private theorem hP_0_1_217_25 : NoCoprimeDiff (IsABand 0 2 48) bT_0_1_217.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_217_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_217_25_0) (by decide))
private theorem hP_0_1_217_105 : NoCoprimeDiff (IsABand 0 2 128) bT_0_1_217.values cT_0_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_105 [rM_0_1_217_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_217_105_0) (by decide))
private theorem hP_0_1_217_121 : NoCoprimeDiff (IsABand 0 2 144) bT_0_1_217.values cT_0_0_121.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_144 h) hDir_0_1_217_121
private theorem hP_0_1_217_201 : NoCoprimeDiff (IsABand 0 2 224) bT_0_1_217.values cT_0_0_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_224 h) hDir_0_1_217_201
private theorem hP_0_1_233_9 : NoCoprimeDiff (IsABand 0 2 16) bT_0_1_233.values cT_0_0_9.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_9 [rM_0_1_233_9_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_233_9_0) (by decide))
private theorem hP_0_1_233_25 : NoCoprimeDiff (IsABand 0 2 32) bT_0_1_233.values cT_0_0_25.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_25 [rM_0_1_233_25_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_233_25_0) (by decide))
private theorem hP_0_1_233_105 : NoCoprimeDiff (IsABand 0 2 112) bT_0_1_233.values cT_0_0_105.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_105 [rM_0_1_233_105_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_233_105_0) (by decide))
private theorem hP_0_1_233_121 : NoCoprimeDiff (IsABand 0 2 128) bT_0_1_233.values cT_0_0_121.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_128 h) hDir_0_1_233_121
private theorem hP_0_1_233_201 : NoCoprimeDiff (IsABand 0 2 208) bT_0_1_233.values cT_0_0_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_208 h) hDir_0_1_233_201
def sbB_0_1_9 : Nat → List Nat
  | 9 => bT_0_1_9.values
  | 25 => bT_0_1_25.values
  | 41 => bT_0_1_41.values
  | 57 => bT_0_1_57.values
  | 73 => bT_0_1_73.values
  | 89 => bT_0_1_89.values
  | 105 => bT_0_1_105.values
  | 121 => bT_0_1_121.values
  | 137 => bT_0_1_137.values
  | 153 => bT_0_1_153.values
  | 169 => bT_0_1_169.values
  | 185 => bT_0_1_185.values
  | 201 => bT_0_1_201.values
  | 217 => bT_0_1_217.values
  | 233 => bT_0_1_233.values
  | _ => []
def sbC_0_1_9 : Nat → List Nat
  | 9 => cT_0_0_9.values
  | 25 => cT_0_0_25.values
  | 105 => cT_0_0_105.values
  | 121 => cT_0_0_121.values
  | 201 => cT_0_0_201.values
  | _ => []
theorem hSB_0_1_9 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 9) (hc16 : c % 16 = 9) (hA : IsABand 0 2 (a % 240) a) (hb : b ∈ sbB_0_1_9 (b % 240)) (hc : c ∈ sbC_0_1_9 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 2) (B := sbB_0_1_9) (C := sbC_0_1_9) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_1_9
  split
  · unfold sbC_0_1_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_9_25
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_9_121
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact hP_0_1_25_9
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_1_25_121
    · exact hP_0_1_25_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact hP_0_1_41_9
    · exact hP_0_1_41_25
    · exact hP_0_1_41_105
    · exact hP_0_1_41_121
    · exact hP_0_1_41_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_57_25
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_57_121
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact hP_0_1_73_9
    · exact hP_0_1_73_25
    · exact hP_0_1_73_105
    · exact hP_0_1_73_121
    · exact hP_0_1_73_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact hP_0_1_89_9
    · exact hP_0_1_89_25
    · exact hP_0_1_89_105
    · exact hP_0_1_89_121
    · exact hP_0_1_89_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_105_121
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact hP_0_1_121_9
    · exact hP_0_1_121_25
    · exact hP_0_1_121_105
    · exact hP_0_1_121_121
    · exact hP_0_1_121_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact hP_0_1_137_9
    · exact hP_0_1_137_25
    · exact hP_0_1_137_105
    · exact hP_0_1_137_121
    · exact hP_0_1_137_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_153_25
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_153_121
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact hP_0_1_169_9
    · exact hP_0_1_169_25
    · exact hP_0_1_169_105
    · exact hP_0_1_169_121
    · exact hP_0_1_169_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact hP_0_1_185_9
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_1_185_121
    · exact hP_0_1_185_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_201_25
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_201_121
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact hP_0_1_217_9
    · exact hP_0_1_217_25
    · exact hP_0_1_217_105
    · exact hP_0_1_217_121
    · exact hP_0_1_217_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_9
    split
    · exact hP_0_1_233_9
    · exact hP_0_1_233_25
    · exact hP_0_1_233_105
    · exact hP_0_1_233_121
    · exact hP_0_1_233_201
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
