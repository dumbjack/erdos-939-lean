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
public import Erdos939.BmBP_57
public import Erdos939.BmBP_59
public import Erdos939.BmBP_61
public import Erdos939.BmBP_63
public import Erdos939.BmBP_65
public import Erdos939.BmBP_66
public import Erdos939.BmBP_68
public import Erdos939.BmBP_70
public import Erdos939.BmBP_72
public import Erdos939.BmB_0_1_195
public import Erdos939.BmB_0_1_3
public import Erdos939.BmCP_17
public import Erdos939.BmCP_20
public import Erdos939.BmCP_22
public import Erdos939.BmC_0_1_3
public import Erdos939.CT_0_1_0
public import Erdos939.CT_0_1_1
public import Erdos939.CT_0_1_2
public import Erdos939.CT_0_1_3
public import Erdos939.Dir_10
public import Erdos939.Dir_11
public import Erdos939.Dir_12
public import Erdos939.Dir_14
public import Erdos939.Dir_15
public import Erdos939.Dir_16
public import Erdos939.Dir_17
public import Erdos939.Dir_18
public import Erdos939.Dir_19
public import Erdos939.Dir_20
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
public import Erdos939.Mp_F_107
public import Erdos939.Mp_F_116
public import Erdos939.Mp_F_129
public import Erdos939.Mp_F_134
public import Erdos939.Mp_F_135
public import Erdos939.Mp_F_143
public import Erdos939.Mp_F_147
public import Erdos939.Mp_F_149
public import Erdos939.Mp_F_156
public import Erdos939.Mp_F_158
public import Erdos939.Mp_F_66
public import Erdos939.Mp_F_75
public import Erdos939.Mp_F_76
public import Erdos939.Mp_F_83
public import Erdos939.Mp_F_88
public import Erdos939.Mp_F_96
public import Erdos939.Mp_R_104
public import Erdos939.Mp_R_105
public import Erdos939.Mp_R_109
public import Erdos939.Mp_R_110
public import Erdos939.Mp_R_113
public import Erdos939.Mp_R_114
public import Erdos939.Mp_R_121
public import Erdos939.Mp_R_122
public import Erdos939.Mp_R_124
public import Erdos939.Mp_R_127
public import Erdos939.Mp_R_128
public import Erdos939.Mp_R_132
public import Erdos939.Mp_R_133
public import Erdos939.Mp_R_138
public import Erdos939.Mp_R_139
public import Erdos939.Mp_R_140
public import Erdos939.Mp_R_145
public import Erdos939.Mp_R_146
public import Erdos939.Mp_R_151
public import Erdos939.Mp_R_153
public import Erdos939.Mp_R_154
public import Erdos939.Mp_R_159
public import Erdos939.Mp_R_160
public import Erdos939.Mp_R_162
public import Erdos939.Mp_R_62
public import Erdos939.Mp_R_63
public import Erdos939.Mp_R_68
public import Erdos939.Mp_R_69
public import Erdos939.Mp_R_70
public import Erdos939.Mp_R_71
public import Erdos939.Mp_R_72
public import Erdos939.Mp_R_77
public import Erdos939.Mp_R_78
public import Erdos939.Mp_R_79
public import Erdos939.Mp_R_85
public import Erdos939.Mp_R_86
public import Erdos939.Mp_R_90
public import Erdos939.Mp_R_92
public import Erdos939.Mp_R_95
public import Erdos939.Mp_R_98

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_3_3_19 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_3.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_3 [rM_0_3_3_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_3_19_0) (by decide))
private theorem hP_0_3_3_35 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_3.values cT_0_1_35.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_3 [rM_0_3_3_35_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_3_35_0) (by decide))
private theorem hP_0_3_3_67 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_3.values cT_0_1_67.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_3 [rM_0_3_3_67_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_3_67_0) (by decide))
private theorem hP_0_3_3_83 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_3.values cT_0_1_83.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_3 [rM_0_3_3_83_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_3_83_0) (by decide))
private theorem hP_0_3_3_115 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_3.values cT_0_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_3 [rM_0_3_3_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_3_115_0) (by decide))
private theorem hP_0_3_19_3 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_19.values cT_0_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_3 [rM_0_3_19_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_19_3_0) (by decide))
private theorem hP_0_3_19_19 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_19.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_19 [rM_0_3_19_19_0,rM_0_3_19_19_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_0_3_19_19_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_0_3_19_19_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_0_3_19_35 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_19.values cT_0_1_35.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_19 [rM_0_3_19_35_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_19_35_0) (by decide))
private theorem hP_0_3_19_51 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_19.values cT_0_1_51.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_19 [rM_0_3_19_51_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_19_51_0) (by decide))
private theorem hP_0_3_19_67 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_19.values cT_0_1_67.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_19 [rM_0_3_19_67_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_19_67_0) (by decide))
private theorem hP_0_3_19_83 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_19.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_19_83
private theorem hP_0_3_19_99 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_19.values cT_0_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_19 [rM_0_3_19_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_19_99_0) (by decide))
private theorem hP_0_3_19_115 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_19.values cT_0_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_19 [rM_0_3_19_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_19_115_0) (by decide))
private theorem hP_0_3_19_147 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_19.values cT_0_1_147.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_19_147
private theorem hP_0_3_19_195 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_19.values cT_0_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_195 [rM_0_3_19_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_19_195_0) (by decide))
private theorem hP_0_3_35_3 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_35.values cT_0_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_3 [rM_0_3_35_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_35_3_0) (by decide))
private theorem hP_0_3_35_19 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_35.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_35 [rM_0_3_35_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_35_19_0) (by decide))
private theorem hP_0_3_35_51 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_35.values cT_0_1_51.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_35 [rM_0_3_35_51_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_35_51_0) (by decide))
private theorem hP_0_3_35_67 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_35.values cT_0_1_67.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_35 [rM_0_3_35_67_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_35_67_0) (by decide))
private theorem hP_0_3_35_83 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_35.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_35_83
private theorem hP_0_3_35_99 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_35.values cT_0_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_35 [rM_0_3_35_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_35_99_0) (by decide))
private theorem hP_0_3_35_147 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_35.values cT_0_1_147.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_35 [rM_0_3_35_147_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_35_147_0) (by decide))
private theorem hP_0_3_51_19 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_51.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_51 [rM_0_3_51_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_51_19_0) (by decide))
private theorem hP_0_3_51_35 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_51.values cT_0_1_35.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_51 [rM_0_3_51_35_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_51_35_0) (by decide))
private theorem hP_0_3_51_67 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_51.values cT_0_1_67.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_51 [rM_0_3_51_67_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_51_67_0) (by decide))
private theorem hP_0_3_51_83 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_51.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_51_83
private theorem hP_0_3_51_115 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_51.values cT_0_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_51 [rM_0_3_51_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_51_115_0) (by decide))
private theorem hP_0_3_67_3 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_67.values cT_0_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_3 [rM_0_3_67_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_67_3_0) (by decide))
private theorem hP_0_3_67_19 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_67.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_19 [rM_0_3_67_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_67_19_0) (by decide))
private theorem hP_0_3_67_35 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_67.values cT_0_1_35.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_67 [rM_0_3_67_35_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_67_35_0) (by decide))
private theorem hP_0_3_67_51 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_67.values cT_0_1_51.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_67_51
private theorem hP_0_3_67_67 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_67.values cT_0_1_67.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_67_67
private theorem hP_0_3_67_83 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_67.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_67_83
private theorem hP_0_3_67_99 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_67.values cT_0_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_67 [rM_0_3_67_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_67_99_0) (by decide))
private theorem hP_0_3_67_115 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_67.values cT_0_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_67 [rM_0_3_67_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_67_115_0) (by decide))
private theorem hP_0_3_67_147 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_67.values cT_0_1_147.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_67_147
private theorem hP_0_3_67_195 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_67.values cT_0_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_195 [rM_0_3_67_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_67_195_0) (by decide))
private theorem hP_0_3_83_3 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_83.values cT_0_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_3 [rM_0_3_83_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_83_3_0) (by decide))
private theorem hP_0_3_83_19 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_83.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_19 [rM_0_3_83_19_0,rM_0_3_83_19_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_0_3_83_19_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_0_3_83_19_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_0_3_83_35 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_83.values cT_0_1_35.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_83 [rM_0_3_83_35_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_83_35_0) (by decide))
private theorem hP_0_3_83_51 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_83.values cT_0_1_51.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_83_51
private theorem hP_0_3_83_67 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_83.values cT_0_1_67.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_83_67
private theorem hP_0_3_83_83 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_83.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_83_83
private theorem hP_0_3_83_99 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_83.values cT_0_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_83 [rM_0_3_83_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_83_99_0) (by decide))
private theorem hP_0_3_83_115 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_83.values cT_0_1_115.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_83_115
private theorem hP_0_3_83_147 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_83.values cT_0_1_147.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_83_147
private theorem hP_0_3_83_195 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_83.values cT_0_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_195 [rM_0_3_83_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_83_195_0) (by decide))
private theorem hP_0_3_99_19 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_99.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_99 [rM_0_3_99_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_99_19_0) (by decide))
private theorem hP_0_3_99_35 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_99.values cT_0_1_35.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_99 [rM_0_3_99_35_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_99_35_0) (by decide))
private theorem hP_0_3_99_67 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_99.values cT_0_1_67.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_99 [rM_0_3_99_67_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_99_67_0) (by decide))
private theorem hP_0_3_99_83 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_99.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_99_83
private theorem hP_0_3_99_115 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_99.values cT_0_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_99 [rM_0_3_99_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_99_115_0) (by decide))
private theorem hP_0_3_115_3 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_115.values cT_0_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_3 [rM_0_3_115_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_115_3_0) (by decide))
private theorem hP_0_3_115_19 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_115.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_115 [rM_0_3_115_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_115_19_0) (by decide))
private theorem hP_0_3_115_51 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_115.values cT_0_1_51.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_115 [rM_0_3_115_51_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_115_51_0) (by decide))
private theorem hP_0_3_115_67 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_115.values cT_0_1_67.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_115 [rM_0_3_115_67_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_115_67_0) (by decide))
private theorem hP_0_3_115_83 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_115.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_115_83
private theorem hP_0_3_115_99 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_115.values cT_0_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_115 [rM_0_3_115_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_115_99_0) (by decide))
private theorem hP_0_3_115_147 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_115.values cT_0_1_147.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_115_147
private theorem hP_0_3_131_3 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_131.values cT_0_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_3 [rM_0_3_131_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_131_3_0) (by decide))
private theorem hP_0_3_131_19 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_131.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_131 [rM_0_3_131_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_131_19_0) (by decide))
private theorem hP_0_3_131_35 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_131.values cT_0_1_35.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_131 [rM_0_3_131_35_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_131_35_0) (by decide))
private theorem hP_0_3_131_51 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_131.values cT_0_1_51.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_131 [rM_0_3_131_51_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_131_51_0) (by decide))
private theorem hP_0_3_131_67 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_131.values cT_0_1_67.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_131_67
private theorem hP_0_3_131_83 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_131.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_131_83
private theorem hP_0_3_131_99 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_131.values cT_0_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_131 [rM_0_3_131_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_131_99_0) (by decide))
private theorem hP_0_3_131_115 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_131.values cT_0_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_131 [rM_0_3_131_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_131_115_0) (by decide))
private theorem hP_0_3_131_147 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_131.values cT_0_1_147.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_131_147
private theorem hP_0_3_131_195 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_131.values cT_0_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_195 [rM_0_3_131_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_131_195_0) (by decide))
private theorem hP_0_3_147_19 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_147.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_147 [rM_0_3_147_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_147_19_0) (by decide))
private theorem hP_0_3_147_35 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_147.values cT_0_1_35.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_147 [rM_0_3_147_35_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_147_35_0) (by decide))
private theorem hP_0_3_147_67 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_147.values cT_0_1_67.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_147 [rM_0_3_147_67_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_147_67_0) (by decide))
private theorem hP_0_3_147_83 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_147.values cT_0_1_83.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_147 [rM_0_3_147_83_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_147_83_0) (by decide))
private theorem hP_0_3_147_115 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_147.values cT_0_1_115.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_147 [rM_0_3_147_115_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_147_115_0) (by decide))
private theorem hP_0_3_163_3 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_163.values cT_0_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_3 [rM_0_3_163_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_163_3_0) (by decide))
private theorem hP_0_3_163_19 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_163.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_19 [rM_0_3_163_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_163_19_0) (by decide))
private theorem hP_0_3_163_35 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_163.values cT_0_1_35.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_163_35
private theorem hP_0_3_163_51 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_163.values cT_0_1_51.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_163_51
private theorem hP_0_3_163_67 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_163.values cT_0_1_67.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_163_67
private theorem hP_0_3_163_83 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_163.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_163_83
private theorem hP_0_3_163_99 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_163.values cT_0_1_99.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_99 [rM_0_3_163_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_163_99_0) (by decide))
private theorem hP_0_3_163_115 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_163.values cT_0_1_115.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_163_115
private theorem hP_0_3_163_147 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_163.values cT_0_1_147.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_163_147
private theorem hP_0_3_163_195 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_163.values cT_0_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_195 [rM_0_3_163_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_163_195_0) (by decide))
private theorem hP_0_3_179_3 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_179.values cT_0_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_3 [rM_0_3_179_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_179_3_0) (by decide))
private theorem hP_0_3_179_19 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_179.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_19 [rM_0_3_179_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_179_19_0) (by decide))
private theorem hP_0_3_179_35 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_179.values cT_0_1_35.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_179 [rM_0_3_179_35_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_179_35_0) (by decide))
private theorem hP_0_3_179_51 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_179.values cT_0_1_51.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_179_51
private theorem hP_0_3_179_67 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_179.values cT_0_1_67.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_179_67
private theorem hP_0_3_179_83 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_179.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_179_83
private theorem hP_0_3_179_99 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_179.values cT_0_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_179 [rM_0_3_179_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_179_99_0) (by decide))
private theorem hP_0_3_179_115 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_179.values cT_0_1_115.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_179_115
private theorem hP_0_3_179_147 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_179.values cT_0_1_147.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_179_147
private theorem hP_0_3_179_195 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_179.values cT_0_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_195 [rM_0_3_179_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_179_195_0) (by decide))
private theorem hP_0_3_195_19 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_195.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_195 [rM_0_3_195_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_195_19_0) (by decide))
private theorem hP_0_3_195_67 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_195.values cT_0_1_67.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_195 [rM_0_3_195_67_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_195_67_0) (by decide))
private theorem hP_0_3_195_83 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_195.values cT_0_1_83.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_195 [rM_0_3_195_83_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_195_83_0) (by decide))
private theorem hP_0_3_211_3 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_211.values cT_0_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_3 [rM_0_3_211_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_211_3_0) (by decide))
private theorem hP_0_3_211_19 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_211.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_19 [rM_0_3_211_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_211_19_0) (by decide))
private theorem hP_0_3_211_35 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_211.values cT_0_1_35.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_211 [rM_0_3_211_35_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_211_35_0) (by decide))
private theorem hP_0_3_211_51 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_211.values cT_0_1_51.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_211_51
private theorem hP_0_3_211_67 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_211.values cT_0_1_67.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_211_67
private theorem hP_0_3_211_83 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_211.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_211_83
private theorem hP_0_3_211_99 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_211.values cT_0_1_99.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_211 [rM_0_3_211_99_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_211_99_0) (by decide))
private theorem hP_0_3_211_115 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_211.values cT_0_1_115.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_211_115
private theorem hP_0_3_211_147 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_211.values cT_0_1_147.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_211_147
private theorem hP_0_3_211_195 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_211.values cT_0_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_195 [rM_0_3_211_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_211_195_0) (by decide))
private theorem hP_0_3_227_3 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_227.values cT_0_1_3.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_3 [rM_0_3_227_3_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_227_3_0) (by decide))
private theorem hP_0_3_227_19 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_227.values cT_0_1_19.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_19 [rM_0_3_227_19_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_227_19_0) (by decide))
private theorem hP_0_3_227_35 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_227.values cT_0_1_35.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_227_35
private theorem hP_0_3_227_51 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_227.values cT_0_1_51.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_227_51
private theorem hP_0_3_227_67 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_227.values cT_0_1_67.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_227_67
private theorem hP_0_3_227_83 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_227.values cT_0_1_83.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_227_83
private theorem hP_0_3_227_99 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_227.values cT_0_1_99.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_227_99
private theorem hP_0_3_227_115 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_227.values cT_0_1_115.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_227_115
private theorem hP_0_3_227_147 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_227.values cT_0_1_147.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_227_147
private theorem hP_0_3_227_195 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_227.values cT_0_1_195.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_195 [rM_0_3_227_195_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_227_195_0) (by decide))
def sbB_0_3_3 : Nat → List Nat
  | 3 => bT_0_1_3.values
  | 19 => bT_0_1_19.values
  | 35 => bT_0_1_35.values
  | 51 => bT_0_1_51.values
  | 67 => bT_0_1_67.values
  | 83 => bT_0_1_83.values
  | 99 => bT_0_1_99.values
  | 115 => bT_0_1_115.values
  | 131 => bT_0_1_131.values
  | 147 => bT_0_1_147.values
  | 163 => bT_0_1_163.values
  | 179 => bT_0_1_179.values
  | 195 => bT_0_1_195.values
  | 211 => bT_0_1_211.values
  | 227 => bT_0_1_227.values
  | _ => []
def sbC_0_3_3 : Nat → List Nat
  | 3 => cT_0_1_3.values
  | 19 => cT_0_1_19.values
  | 35 => cT_0_1_35.values
  | 51 => cT_0_1_51.values
  | 67 => cT_0_1_67.values
  | 83 => cT_0_1_83.values
  | 99 => cT_0_1_99.values
  | 115 => cT_0_1_115.values
  | 147 => cT_0_1_147.values
  | 195 => cT_0_1_195.values
  | _ => []
theorem hSB_0_3_3 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 3) (hc16 : c % 16 = 3) (hA : IsABand 0 3 (a % 240) a) (hb : b ∈ sbB_0_3_3 (b % 240)) (hc : c ∈ sbC_0_3_3 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 3) (B := sbB_0_3_3) (C := sbC_0_3_3) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_3_3
  split
  · unfold sbC_0_3_3
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_3_19
    · exact hP_0_3_3_35
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_3_67
    · exact hP_0_3_3_83
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_3_115
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact hP_0_3_19_3
    · exact hP_0_3_19_19
    · exact hP_0_3_19_35
    · exact hP_0_3_19_51
    · exact hP_0_3_19_67
    · exact hP_0_3_19_83
    · exact hP_0_3_19_99
    · exact hP_0_3_19_115
    · exact hP_0_3_19_147
    · exact hP_0_3_19_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact hP_0_3_35_3
    · exact hP_0_3_35_19
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_35_51
    · exact hP_0_3_35_67
    · exact hP_0_3_35_83
    · exact hP_0_3_35_99
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_35_147
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_51_19
    · exact hP_0_3_51_35
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_51_67
    · exact hP_0_3_51_83
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_51_115
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact hP_0_3_67_3
    · exact hP_0_3_67_19
    · exact hP_0_3_67_35
    · exact hP_0_3_67_51
    · exact hP_0_3_67_67
    · exact hP_0_3_67_83
    · exact hP_0_3_67_99
    · exact hP_0_3_67_115
    · exact hP_0_3_67_147
    · exact hP_0_3_67_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact hP_0_3_83_3
    · exact hP_0_3_83_19
    · exact hP_0_3_83_35
    · exact hP_0_3_83_51
    · exact hP_0_3_83_67
    · exact hP_0_3_83_83
    · exact hP_0_3_83_99
    · exact hP_0_3_83_115
    · exact hP_0_3_83_147
    · exact hP_0_3_83_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_99_19
    · exact hP_0_3_99_35
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_99_67
    · exact hP_0_3_99_83
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_99_115
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact hP_0_3_115_3
    · exact hP_0_3_115_19
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_115_51
    · exact hP_0_3_115_67
    · exact hP_0_3_115_83
    · exact hP_0_3_115_99
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_115_147
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact hP_0_3_131_3
    · exact hP_0_3_131_19
    · exact hP_0_3_131_35
    · exact hP_0_3_131_51
    · exact hP_0_3_131_67
    · exact hP_0_3_131_83
    · exact hP_0_3_131_99
    · exact hP_0_3_131_115
    · exact hP_0_3_131_147
    · exact hP_0_3_131_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_147_19
    · exact hP_0_3_147_35
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_147_67
    · exact hP_0_3_147_83
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_147_115
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact hP_0_3_163_3
    · exact hP_0_3_163_19
    · exact hP_0_3_163_35
    · exact hP_0_3_163_51
    · exact hP_0_3_163_67
    · exact hP_0_3_163_83
    · exact hP_0_3_163_99
    · exact hP_0_3_163_115
    · exact hP_0_3_163_147
    · exact hP_0_3_163_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact hP_0_3_179_3
    · exact hP_0_3_179_19
    · exact hP_0_3_179_35
    · exact hP_0_3_179_51
    · exact hP_0_3_179_67
    · exact hP_0_3_179_83
    · exact hP_0_3_179_99
    · exact hP_0_3_179_115
    · exact hP_0_3_179_147
    · exact hP_0_3_179_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_195_19
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_195_67
    · exact hP_0_3_195_83
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact hP_0_3_211_3
    · exact hP_0_3_211_19
    · exact hP_0_3_211_35
    · exact hP_0_3_211_51
    · exact hP_0_3_211_67
    · exact hP_0_3_211_83
    · exact hP_0_3_211_99
    · exact hP_0_3_211_115
    · exact hP_0_3_211_147
    · exact hP_0_3_211_195
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_3
    split
    · exact hP_0_3_227_3
    · exact hP_0_3_227_19
    · exact hP_0_3_227_35
    · exact hP_0_3_227_51
    · exact hP_0_3_227_67
    · exact hP_0_3_227_83
    · exact hP_0_3_227_99
    · exact hP_0_3_227_115
    · exact hP_0_3_227_147
    · exact hP_0_3_227_195
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
