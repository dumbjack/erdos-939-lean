module
public import Erdos939.ADefs
public import Erdos939.AWrap_0_3
public import Erdos939.BT_0_1_0
public import Erdos939.BT_0_1_1
public import Erdos939.BT_0_1_2
public import Erdos939.BT_0_1_3
public import Erdos939.BT_0_1_4
public import Erdos939.BT_0_1_5
public import Erdos939.BmBP_54
public import Erdos939.BmBP_56
public import Erdos939.BmBP_59
public import Erdos939.BmBP_61
public import Erdos939.BmBP_63
public import Erdos939.BmBP_65
public import Erdos939.BmBP_66
public import Erdos939.BmBP_67
public import Erdos939.BmBP_70
public import Erdos939.BmBP_73
public import Erdos939.BmCP_17
public import Erdos939.CT_0_1_0
public import Erdos939.CT_0_1_1
public import Erdos939.CT_0_1_2
public import Erdos939.CT_0_1_3
public import Erdos939.Dir_10
public import Erdos939.Dir_11
public import Erdos939.Dir_12
public import Erdos939.Dir_13
public import Erdos939.Dir_14
public import Erdos939.Dir_15
public import Erdos939.Dir_16
public import Erdos939.Dir_17
public import Erdos939.Dir_18
public import Erdos939.Dir_19
public import Erdos939.Dir_21
public import Erdos939.Dir_22
public import Erdos939.Dir_23
public import Erdos939.Dir_24
public import Erdos939.Dir_25
public import Erdos939.Dir_26
public import Erdos939.Dir_27
public import Erdos939.Dir_28
public import Erdos939.Dir_3
public import Erdos939.Dir_4
public import Erdos939.Dir_5
public import Erdos939.Dir_6
public import Erdos939.Dir_7
public import Erdos939.Dir_8
public import Erdos939.Dir_9
public import Erdos939.Mp_F_102
public import Erdos939.Mp_F_108
public import Erdos939.Mp_F_117
public import Erdos939.Mp_F_129
public import Erdos939.Mp_F_134
public import Erdos939.Mp_F_148
public import Erdos939.Mp_F_65
public import Erdos939.Mp_F_83
public import Erdos939.Mp_F_89
public import Erdos939.Mp_R_100
public import Erdos939.Mp_R_111
public import Erdos939.Mp_R_112
public import Erdos939.Mp_R_122
public import Erdos939.Mp_R_123
public import Erdos939.Mp_R_127
public import Erdos939.Mp_R_131
public import Erdos939.Mp_R_132
public import Erdos939.Mp_R_138
public import Erdos939.Mp_R_140
public import Erdos939.Mp_R_144
public import Erdos939.Mp_R_146
public import Erdos939.Mp_R_150
public import Erdos939.Mp_R_151
public import Erdos939.Mp_R_159
public import Erdos939.Mp_R_161
public import Erdos939.Mp_R_62
public import Erdos939.Mp_R_69
public import Erdos939.Mp_R_79
public import Erdos939.Mp_R_81
public import Erdos939.Mp_R_82
public import Erdos939.Mp_R_85
public import Erdos939.Mp_R_93

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_3_1_17 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_1.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_17 [rM_0_3_1_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_1_17_0) (by decide))
private theorem hP_0_3_1_33 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_1.values cT_0_1_33.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_1_33
private theorem hP_0_3_1_65 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_1.values cT_0_1_65.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_1_65
private theorem hP_0_3_1_97 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_1.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_1_97
private theorem hP_0_3_1_113 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_1.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_1_113
private theorem hP_0_3_1_177 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_1.values cT_0_1_177.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_1_177
private theorem hP_0_3_1_225 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_1.values cT_0_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_1_225
private theorem hP_0_3_17_17 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_17.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_17 [rM_0_3_17_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_17_17_0) (by decide))
private theorem hP_0_3_17_33 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_17.values cT_0_1_33.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_17 [rM_0_3_17_33_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_17_33_0) (by decide))
private theorem hP_0_3_17_65 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_17.values cT_0_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_17 [rM_0_3_17_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_17_65_0) (by decide))
private theorem hP_0_3_17_97 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_17.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_17_97
private theorem hP_0_3_17_113 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_17.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_17_113
private theorem hP_0_3_17_177 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_17.values cT_0_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_17 [rM_0_3_17_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_17_177_0) (by decide))
private theorem hP_0_3_17_225 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_17.values cT_0_1_225.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_17 [rM_0_3_17_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_17_225_0) (by decide))
private theorem hP_0_3_33_17 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_33.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_33 [rM_0_3_33_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_33_17_0) (by decide))
private theorem hP_0_3_33_65 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_33.values cT_0_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_33 [rM_0_3_33_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_33_65_0) (by decide))
private theorem hP_0_3_33_97 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_33.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_33_97
private theorem hP_0_3_33_113 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_33.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_33_113
private theorem hP_0_3_49_17 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_49.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_17 [rM_0_3_49_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_49_17_0) (by decide))
private theorem hP_0_3_49_33 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_49.values cT_0_1_33.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_49_33
private theorem hP_0_3_49_65 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_49.values cT_0_1_65.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_49_65
private theorem hP_0_3_49_97 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_49.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_49_97
private theorem hP_0_3_49_113 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_49.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_49_113
private theorem hP_0_3_49_177 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_49.values cT_0_1_177.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_49_177
private theorem hP_0_3_49_225 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_49.values cT_0_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_49_225
private theorem hP_0_3_65_17 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_65.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_65 [rM_0_3_65_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_65_17_0) (by decide))
private theorem hP_0_3_65_33 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_65.values cT_0_1_33.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_65 [rM_0_3_65_33_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_65_33_0) (by decide))
private theorem hP_0_3_65_97 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_65.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_65_97
private theorem hP_0_3_65_113 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_65.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_65_113
private theorem hP_0_3_65_177 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_65.values cT_0_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_65 [rM_0_3_65_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_65_177_0) (by decide))
private theorem hP_0_3_81_17 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_81.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_17 [rM_0_3_81_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_81_17_0) (by decide))
private theorem hP_0_3_81_65 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_81.values cT_0_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_81 [rM_0_3_81_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_81_65_0) (by decide))
private theorem hP_0_3_81_97 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_81.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_81_97
private theorem hP_0_3_81_113 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_81.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_81_113
private theorem hP_0_3_97_17 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_97.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_17 [rM_0_3_97_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_97_17_0) (by decide))
private theorem hP_0_3_97_33 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_97.values cT_0_1_33.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_97 [rM_0_3_97_33_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_97_33_0) (by decide))
private theorem hP_0_3_97_65 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_97.values cT_0_1_65.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_97_65
private theorem hP_0_3_97_97 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_97.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_97_97
private theorem hP_0_3_97_113 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_97.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_97_113
private theorem hP_0_3_97_177 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_97.values cT_0_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_97 [rM_0_3_97_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_97_177_0) (by decide))
private theorem hP_0_3_97_225 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_97.values cT_0_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_97_225
private theorem hP_0_3_113_17 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_113.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_113 [rM_0_3_113_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_113_17_0) (by decide))
private theorem hP_0_3_113_33 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_113.values cT_0_1_33.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_113 [rM_0_3_113_33_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_113_33_0) (by decide))
private theorem hP_0_3_113_65 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_113.values cT_0_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_113 [rM_0_3_113_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_113_65_0) (by decide))
private theorem hP_0_3_113_97 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_113.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_113_97
private theorem hP_0_3_113_113 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_113.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_113_113
private theorem hP_0_3_113_177 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_113.values cT_0_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_113 [rM_0_3_113_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_113_177_0) (by decide))
private theorem hP_0_3_113_225 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_113.values cT_0_1_225.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_113 [rM_0_3_113_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_113_225_0) (by decide))
private theorem hP_0_3_129_17 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_129.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_17 [rM_0_3_129_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_129_17_0) (by decide))
private theorem hP_0_3_129_65 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_129.values cT_0_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_129 [rM_0_3_129_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_129_65_0) (by decide))
private theorem hP_0_3_129_97 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_129.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_129_97
private theorem hP_0_3_129_113 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_129.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_129_113
private theorem hP_0_3_145_17 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_145.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_17 [rM_0_3_145_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_145_17_0) (by decide))
private theorem hP_0_3_145_33 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_145.values cT_0_1_33.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_145 [rM_0_3_145_33_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_145_33_0) (by decide))
private theorem hP_0_3_145_97 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_145.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_145_97
private theorem hP_0_3_145_113 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_145.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_145_113
private theorem hP_0_3_145_177 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_145.values cT_0_1_177.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_145 [rM_0_3_145_177_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_145_177_0) (by decide))
private theorem hP_0_3_161_17 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_161.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_17 [rM_0_3_161_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_161_17_0) (by decide))
private theorem hP_0_3_161_33 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_161.values cT_0_1_33.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_161_33
private theorem hP_0_3_161_65 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_161.values cT_0_1_65.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_161_65
private theorem hP_0_3_161_97 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_161.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_161_97
private theorem hP_0_3_161_113 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_161.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_161_113
private theorem hP_0_3_161_177 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_161.values cT_0_1_177.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_161_177
private theorem hP_0_3_161_225 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_161.values cT_0_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_161_225
private theorem hP_0_3_177_17 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_177.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_177 [rM_0_3_177_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_177_17_0) (by decide))
private theorem hP_0_3_177_65 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_177.values cT_0_1_65.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_177 [rM_0_3_177_65_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_177_65_0) (by decide))
private theorem hP_0_3_177_97 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_177.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_177_97
private theorem hP_0_3_177_113 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_177.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_177_113
private theorem hP_0_3_193_17 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_193.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_17 [rM_0_3_193_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_193_17_0) (by decide))
private theorem hP_0_3_193_33 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_193.values cT_0_1_33.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_193_33
private theorem hP_0_3_193_65 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_193.values cT_0_1_65.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_193_65
private theorem hP_0_3_193_97 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_193.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_193_97
private theorem hP_0_3_193_113 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_193.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_193_113
private theorem hP_0_3_193_177 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_193.values cT_0_1_177.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_193_177
private theorem hP_0_3_193_225 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_193.values cT_0_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_193_225
private theorem hP_0_3_209_17 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_209.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_17 [rM_0_3_209_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_209_17_0) (by decide))
private theorem hP_0_3_209_33 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_209.values cT_0_1_33.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_209_33
private theorem hP_0_3_209_65 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_209.values cT_0_1_65.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_209_65
private theorem hP_0_3_209_97 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_209.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_209_97
private theorem hP_0_3_209_113 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_209.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_209_113
private theorem hP_0_3_209_177 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_209.values cT_0_1_177.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_209_177
private theorem hP_0_3_209_225 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_209.values cT_0_1_225.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_209_225
private theorem hP_0_3_225_17 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_225.values cT_0_1_17.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_225 [rM_0_3_225_17_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_225_17_0) (by decide))
private theorem hP_0_3_225_97 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_225.values cT_0_1_97.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_225_97
private theorem hP_0_3_225_113 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_225.values cT_0_1_113.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_225_113
def sbB_0_3_1 : Nat → List Nat
  | 1 => bT_0_1_1.values
  | 17 => bT_0_1_17.values
  | 33 => bT_0_1_33.values
  | 49 => bT_0_1_49.values
  | 65 => bT_0_1_65.values
  | 81 => bT_0_1_81.values
  | 97 => bT_0_1_97.values
  | 113 => bT_0_1_113.values
  | 129 => bT_0_1_129.values
  | 145 => bT_0_1_145.values
  | 161 => bT_0_1_161.values
  | 177 => bT_0_1_177.values
  | 193 => bT_0_1_193.values
  | 209 => bT_0_1_209.values
  | 225 => bT_0_1_225.values
  | _ => []
def sbC_0_3_1 : Nat → List Nat
  | 17 => cT_0_1_17.values
  | 33 => cT_0_1_33.values
  | 65 => cT_0_1_65.values
  | 97 => cT_0_1_97.values
  | 113 => cT_0_1_113.values
  | 177 => cT_0_1_177.values
  | 225 => cT_0_1_225.values
  | _ => []
theorem hSB_0_3_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 0 3 (a % 240) a) (hb : b ∈ sbB_0_3_1 (b % 240)) (hc : c ∈ sbC_0_3_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 3) (B := sbB_0_3_1) (C := sbC_0_3_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_3_1
  split
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_1_17
    · exact hP_0_3_1_33
    · exact hP_0_3_1_65
    · exact hP_0_3_1_97
    · exact hP_0_3_1_113
    · exact hP_0_3_1_177
    · exact hP_0_3_1_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_17_17
    · exact hP_0_3_17_33
    · exact hP_0_3_17_65
    · exact hP_0_3_17_97
    · exact hP_0_3_17_113
    · exact hP_0_3_17_177
    · exact hP_0_3_17_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_33_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_33_65
    · exact hP_0_3_33_97
    · exact hP_0_3_33_113
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_49_17
    · exact hP_0_3_49_33
    · exact hP_0_3_49_65
    · exact hP_0_3_49_97
    · exact hP_0_3_49_113
    · exact hP_0_3_49_177
    · exact hP_0_3_49_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_65_17
    · exact hP_0_3_65_33
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_65_97
    · exact hP_0_3_65_113
    · exact hP_0_3_65_177
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_81_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_81_65
    · exact hP_0_3_81_97
    · exact hP_0_3_81_113
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_97_17
    · exact hP_0_3_97_33
    · exact hP_0_3_97_65
    · exact hP_0_3_97_97
    · exact hP_0_3_97_113
    · exact hP_0_3_97_177
    · exact hP_0_3_97_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_113_17
    · exact hP_0_3_113_33
    · exact hP_0_3_113_65
    · exact hP_0_3_113_97
    · exact hP_0_3_113_113
    · exact hP_0_3_113_177
    · exact hP_0_3_113_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_129_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_129_65
    · exact hP_0_3_129_97
    · exact hP_0_3_129_113
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_145_17
    · exact hP_0_3_145_33
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_145_97
    · exact hP_0_3_145_113
    · exact hP_0_3_145_177
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_161_17
    · exact hP_0_3_161_33
    · exact hP_0_3_161_65
    · exact hP_0_3_161_97
    · exact hP_0_3_161_113
    · exact hP_0_3_161_177
    · exact hP_0_3_161_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_177_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_177_65
    · exact hP_0_3_177_97
    · exact hP_0_3_177_113
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_193_17
    · exact hP_0_3_193_33
    · exact hP_0_3_193_65
    · exact hP_0_3_193_97
    · exact hP_0_3_193_113
    · exact hP_0_3_193_177
    · exact hP_0_3_193_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_209_17
    · exact hP_0_3_209_33
    · exact hP_0_3_209_65
    · exact hP_0_3_209_97
    · exact hP_0_3_209_113
    · exact hP_0_3_209_177
    · exact hP_0_3_209_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_1
    split
    · exact hP_0_3_225_17
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_225_97
    · exact hP_0_3_225_113
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
