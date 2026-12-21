module
public import Erdos939.ADefs
public import Erdos939.AWrap_0_3
public import Erdos939.BT_0_1_0
public import Erdos939.BT_0_1_1
public import Erdos939.BT_0_1_2
public import Erdos939.BT_0_1_3
public import Erdos939.BT_0_1_4
public import Erdos939.BT_0_1_5
public import Erdos939.BmBP_53
public import Erdos939.BmBP_57
public import Erdos939.BmBP_58
public import Erdos939.BmBP_62
public import Erdos939.BmBP_65
public import Erdos939.BmBP_67
public import Erdos939.BmBP_68
public import Erdos939.BmBP_69
public import Erdos939.BmBP_73
public import Erdos939.BmBP_74
public import Erdos939.BmB_0_1_27
public import Erdos939.BmB_0_1_75
public import Erdos939.BmCP_16
public import Erdos939.BmCP_18
public import Erdos939.BmCP_19
public import Erdos939.BmCP_21
public import Erdos939.CT_0_1_0
public import Erdos939.CT_0_1_1
public import Erdos939.CT_0_1_2
public import Erdos939.CT_0_1_3
public import Erdos939.Dir_11
public import Erdos939.Dir_12
public import Erdos939.Dir_13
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
public import Erdos939.Mp_F_107
public import Erdos939.Mp_F_108
public import Erdos939.Mp_F_117
public import Erdos939.Mp_F_125
public import Erdos939.Mp_F_129
public import Erdos939.Mp_F_135
public import Erdos939.Mp_F_143
public import Erdos939.Mp_F_147
public import Erdos939.Mp_F_148
public import Erdos939.Mp_F_149
public import Erdos939.Mp_F_157
public import Erdos939.Mp_F_158
public import Erdos939.Mp_F_65
public import Erdos939.Mp_F_66
public import Erdos939.Mp_F_75
public import Erdos939.Mp_F_76
public import Erdos939.Mp_F_83
public import Erdos939.Mp_F_88
public import Erdos939.Mp_F_89
public import Erdos939.Mp_F_96
public import Erdos939.Mp_R_100
public import Erdos939.Mp_R_101
public import Erdos939.Mp_R_104
public import Erdos939.Mp_R_105
public import Erdos939.Mp_R_109
public import Erdos939.Mp_R_110
public import Erdos939.Mp_R_111
public import Erdos939.Mp_R_112
public import Erdos939.Mp_R_113
public import Erdos939.Mp_R_119
public import Erdos939.Mp_R_120
public import Erdos939.Mp_R_121
public import Erdos939.Mp_R_122
public import Erdos939.Mp_R_123
public import Erdos939.Mp_R_127
public import Erdos939.Mp_R_128
public import Erdos939.Mp_R_131
public import Erdos939.Mp_R_132
public import Erdos939.Mp_R_138
public import Erdos939.Mp_R_139
public import Erdos939.Mp_R_141
public import Erdos939.Mp_R_142
public import Erdos939.Mp_R_145
public import Erdos939.Mp_R_150
public import Erdos939.Mp_R_152
public import Erdos939.Mp_R_154
public import Erdos939.Mp_R_159
public import Erdos939.Mp_R_160
public import Erdos939.Mp_R_161
public import Erdos939.Mp_R_162
public import Erdos939.Mp_R_163
public import Erdos939.Mp_R_62
public import Erdos939.Mp_R_63
public import Erdos939.Mp_R_69
public import Erdos939.Mp_R_71
public import Erdos939.Mp_R_73
public import Erdos939.Mp_R_74
public import Erdos939.Mp_R_77
public import Erdos939.Mp_R_78
public import Erdos939.Mp_R_80
public import Erdos939.Mp_R_81
public import Erdos939.Mp_R_82
public import Erdos939.Mp_R_85
public import Erdos939.Mp_R_87
public import Erdos939.Mp_R_90
public import Erdos939.Mp_R_91
public import Erdos939.Mp_R_92
public import Erdos939.Mp_R_93
public import Erdos939.Mp_R_94
public import Erdos939.Mp_R_95
public import Erdos939.Mp_R_99

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_3_11_11 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_11.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_11 [rM_0_3_11_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_11_11_0) (by decide))
private theorem hP_0_3_11_27 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_11.values cT_0_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_27 [rM_0_3_11_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_11_27_0) (by decide))
private theorem hP_0_3_11_43 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_11.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_11 [rM_0_3_11_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_11_43_0) (by decide))
private theorem hP_0_3_11_59 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_11.values cT_0_1_59.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_11 [rM_0_3_11_59_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_11_59_0) (by decide))
private theorem hP_0_3_11_75 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_11.values cT_0_1_75.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_11 [rM_0_3_11_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_11_75_0) (by decide))
private theorem hP_0_3_11_91 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_11.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_11_91
private theorem hP_0_3_11_107 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_11.values cT_0_1_107.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_11 [rM_0_3_11_107_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_11_107_0) (by decide))
private theorem hP_0_3_11_123 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_11.values cT_0_1_123.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_11 [rM_0_3_11_123_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_11_123_0) (by decide))
private theorem hP_0_3_11_139 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_11.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_11_139
private theorem hP_0_3_11_155 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_11.values cT_0_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_11 [rM_0_3_11_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_11_155_0) (by decide))
private theorem hP_0_3_11_171 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_11.values cT_0_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_11 [rM_0_3_11_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_11_171_0) (by decide))
private theorem hP_0_3_11_219 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_11.values cT_0_1_219.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_11 [rM_0_3_11_219_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_11_219_0) (by decide))
private theorem hP_0_3_11_235 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_11.values cT_0_1_235.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_11 [rM_0_3_11_235_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_11_235_0) (by decide))
private theorem hP_0_3_27_11 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_27.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_27 [rM_0_3_27_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_27_11_0) (by decide))
private theorem hP_0_3_27_43 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_27.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_27 [rM_0_3_27_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_27_43_0) (by decide))
private theorem hP_0_3_27_59 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_27.values cT_0_1_59.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_27 [rM_0_3_27_59_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_27_59_0) (by decide))
private theorem hP_0_3_27_91 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_27.values cT_0_1_91.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_27 [rM_0_3_27_91_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_27_91_0) (by decide))
private theorem hP_0_3_27_107 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_27.values cT_0_1_107.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_27 [rM_0_3_27_107_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_27_107_0) (by decide))
private theorem hP_0_3_27_139 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_27.values cT_0_1_139.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_27 [rM_0_3_27_139_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_27_139_0) (by decide))
private theorem hP_0_3_27_155 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_27.values cT_0_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_27 [rM_0_3_27_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_27_155_0) (by decide))
private theorem hP_0_3_27_235 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_27.values cT_0_1_235.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_27 [rM_0_3_27_235_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_27_235_0) (by decide))
private theorem hP_0_3_43_11 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_43.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_11 [rM_0_3_43_11_0,rM_0_3_43_11_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_0_3_43_11_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_0_3_43_11_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_0_3_43_27 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_43.values cT_0_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_27 [rM_0_3_43_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_43_27_0) (by decide))
private theorem hP_0_3_43_43 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_43.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_43 [rM_0_3_43_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_43_43_0) (by decide))
private theorem hP_0_3_43_59 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_43.values cT_0_1_59.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_43_59
private theorem hP_0_3_43_75 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_43.values cT_0_1_75.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_75 [rM_0_3_43_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_43_75_0) (by decide))
private theorem hP_0_3_43_91 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_43.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_43_91
private theorem hP_0_3_43_107 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_43.values cT_0_1_107.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_43_107
private theorem hP_0_3_43_123 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_43.values cT_0_1_123.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_43_123
private theorem hP_0_3_43_139 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_43.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_43_139
private theorem hP_0_3_43_155 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_43.values cT_0_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_43 [rM_0_3_43_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_43_155_0) (by decide))
private theorem hP_0_3_43_171 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_43.values cT_0_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_43 [rM_0_3_43_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_43_171_0) (by decide))
private theorem hP_0_3_43_219 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_43.values cT_0_1_219.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_43_219
private theorem hP_0_3_43_235 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_43.values cT_0_1_235.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_43_235
private theorem hP_0_3_59_11 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_59.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_11 [rM_0_3_59_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_59_11_0) (by decide))
private theorem hP_0_3_59_27 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_59.values cT_0_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_27 [rM_0_3_59_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_59_27_0) (by decide))
private theorem hP_0_3_59_43 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_59.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_59 [rM_0_3_59_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_59_43_0) (by decide))
private theorem hP_0_3_59_59 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_59.values cT_0_1_59.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_59_59
private theorem hP_0_3_59_75 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_59.values cT_0_1_75.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_75 [rM_0_3_59_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_59_75_0) (by decide))
private theorem hP_0_3_59_91 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_59.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_59_91
private theorem hP_0_3_59_107 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_59.values cT_0_1_107.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_59_107
private theorem hP_0_3_59_123 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_59.values cT_0_1_123.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_59_123
private theorem hP_0_3_59_139 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_59.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_59_139
private theorem hP_0_3_59_155 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_59.values cT_0_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_59 [rM_0_3_59_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_59_155_0) (by decide))
private theorem hP_0_3_59_171 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_59.values cT_0_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_59 [rM_0_3_59_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_59_171_0) (by decide))
private theorem hP_0_3_59_219 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_59.values cT_0_1_219.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_59_219
private theorem hP_0_3_59_235 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_59.values cT_0_1_235.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_59_235
private theorem hP_0_3_75_11 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_75.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_75 [rM_0_3_75_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_75_11_0) (by decide))
private theorem hP_0_3_75_43 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_75.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_75 [rM_0_3_75_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_75_43_0) (by decide))
private theorem hP_0_3_75_59 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_75.values cT_0_1_59.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_75 [rM_0_3_75_59_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_75_59_0) (by decide))
private theorem hP_0_3_75_91 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_75.values cT_0_1_91.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_75 [rM_0_3_75_91_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_75_91_0) (by decide))
private theorem hP_0_3_75_107 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_75.values cT_0_1_107.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_75 [rM_0_3_75_107_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_75_107_0) (by decide))
private theorem hP_0_3_75_139 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_75.values cT_0_1_139.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_75 [rM_0_3_75_139_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_75_139_0) (by decide))
private theorem hP_0_3_91_11 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_91.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_11 [rM_0_3_91_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_91_11_0) (by decide))
private theorem hP_0_3_91_27 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_91.values cT_0_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_27 [rM_0_3_91_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_91_27_0) (by decide))
private theorem hP_0_3_91_43 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_91.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_91 [rM_0_3_91_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_91_43_0) (by decide))
private theorem hP_0_3_91_59 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_91.values cT_0_1_59.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_91_59
private theorem hP_0_3_91_75 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_91.values cT_0_1_75.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_75 [rM_0_3_91_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_91_75_0) (by decide))
private theorem hP_0_3_91_91 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_91.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_91_91
private theorem hP_0_3_91_107 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_91.values cT_0_1_107.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_91_107
private theorem hP_0_3_91_123 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_91.values cT_0_1_123.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_91_123
private theorem hP_0_3_91_139 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_91.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_91_139
private theorem hP_0_3_91_155 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_91.values cT_0_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_91 [rM_0_3_91_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_91_155_0) (by decide))
private theorem hP_0_3_91_171 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_91.values cT_0_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_91 [rM_0_3_91_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_91_171_0) (by decide))
private theorem hP_0_3_91_219 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_91.values cT_0_1_219.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_91_219
private theorem hP_0_3_91_235 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_91.values cT_0_1_235.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_91_235
private theorem hP_0_3_107_11 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_107.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_11 [rM_0_3_107_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_107_11_0) (by decide))
private theorem hP_0_3_107_27 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_107.values cT_0_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_27 [rM_0_3_107_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_107_27_0) (by decide))
private theorem hP_0_3_107_43 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_107.values cT_0_1_43.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_107_43
private theorem hP_0_3_107_59 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_107.values cT_0_1_59.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_107_59
private theorem hP_0_3_107_75 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_107.values cT_0_1_75.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_75 [rM_0_3_107_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_107_75_0) (by decide))
private theorem hP_0_3_107_91 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_107.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_107_91
private theorem hP_0_3_107_107 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_107.values cT_0_1_107.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_107_107
private theorem hP_0_3_107_123 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_107.values cT_0_1_123.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_107_123
private theorem hP_0_3_107_139 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_107.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_107_139
private theorem hP_0_3_107_155 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_107.values cT_0_1_155.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_155 [rM_0_3_107_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_107_155_0) (by decide))
private theorem hP_0_3_107_171 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_107.values cT_0_1_171.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_171 [rM_0_3_107_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_107_171_0) (by decide))
private theorem hP_0_3_107_219 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_107.values cT_0_1_219.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_107_219
private theorem hP_0_3_107_235 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_107.values cT_0_1_235.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_107_235
private theorem hP_0_3_123_11 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_123.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_123 [rM_0_3_123_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_123_11_0) (by decide))
private theorem hP_0_3_123_43 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_123.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_123 [rM_0_3_123_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_123_43_0) (by decide))
private theorem hP_0_3_123_59 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_123.values cT_0_1_59.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_123 [rM_0_3_123_59_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_123_59_0) (by decide))
private theorem hP_0_3_123_91 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_123.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_123_91
private theorem hP_0_3_123_107 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_123.values cT_0_1_107.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_123 [rM_0_3_123_107_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_123_107_0) (by decide))
private theorem hP_0_3_123_139 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_123.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_123_139
private theorem hP_0_3_123_155 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_123.values cT_0_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_123 [rM_0_3_123_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_123_155_0) (by decide))
private theorem hP_0_3_123_235 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_123.values cT_0_1_235.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_123 [rM_0_3_123_235_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_123_235_0) (by decide))
private theorem hP_0_3_139_11 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_139.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_11 [rM_0_3_139_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_139_11_0) (by decide))
private theorem hP_0_3_139_27 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_139.values cT_0_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_27 [rM_0_3_139_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_139_27_0) (by decide))
private theorem hP_0_3_139_43 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_139.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_139 [rM_0_3_139_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_139_43_0) (by decide))
private theorem hP_0_3_139_59 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_139.values cT_0_1_59.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_139_59
private theorem hP_0_3_139_75 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_139.values cT_0_1_75.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_75 [rM_0_3_139_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_139_75_0) (by decide))
private theorem hP_0_3_139_91 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_139.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_139_91
private theorem hP_0_3_139_107 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_139.values cT_0_1_107.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_139_107
private theorem hP_0_3_139_123 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_139.values cT_0_1_123.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_139_123
private theorem hP_0_3_139_139 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_139.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_139_139
private theorem hP_0_3_139_155 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_139.values cT_0_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_139 [rM_0_3_139_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_139_155_0) (by decide))
private theorem hP_0_3_139_171 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_139.values cT_0_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_139 [rM_0_3_139_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_139_171_0) (by decide))
private theorem hP_0_3_139_219 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_139.values cT_0_1_219.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_139_219
private theorem hP_0_3_139_235 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_139.values cT_0_1_235.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_139_235
private theorem hP_0_3_155_11 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_155.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_155 [rM_0_3_155_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_155_11_0) (by decide))
private theorem hP_0_3_155_27 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_155.values cT_0_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_27 [rM_0_3_155_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_155_27_0) (by decide))
private theorem hP_0_3_155_43 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_155.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_155 [rM_0_3_155_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_155_43_0) (by decide))
private theorem hP_0_3_155_59 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_155.values cT_0_1_59.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_155 [rM_0_3_155_59_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_155_59_0) (by decide))
private theorem hP_0_3_155_91 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_155.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_155_91
private theorem hP_0_3_155_107 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_155.values cT_0_1_107.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_155_107
private theorem hP_0_3_155_123 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_155.values cT_0_1_123.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_155 [rM_0_3_155_123_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_155_123_0) (by decide))
private theorem hP_0_3_155_139 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_155.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_155_139
private theorem hP_0_3_155_171 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_155.values cT_0_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_155 [rM_0_3_155_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_155_171_0) (by decide))
private theorem hP_0_3_155_219 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_155.values cT_0_1_219.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_155 [rM_0_3_155_219_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_155_219_0) (by decide))
private theorem hP_0_3_171_11 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_171.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_171 [rM_0_3_171_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_171_11_0) (by decide))
private theorem hP_0_3_171_43 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_171.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_171 [rM_0_3_171_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_171_43_0) (by decide))
private theorem hP_0_3_171_59 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_171.values cT_0_1_59.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_171 [rM_0_3_171_59_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_171_59_0) (by decide))
private theorem hP_0_3_171_91 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_171.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_171_91
private theorem hP_0_3_171_107 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_171.values cT_0_1_107.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_171_107
private theorem hP_0_3_171_139 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_171.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_171_139
private theorem hP_0_3_171_155 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_171.values cT_0_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_171 [rM_0_3_171_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_171_155_0) (by decide))
private theorem hP_0_3_171_235 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_171.values cT_0_1_235.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_171 [rM_0_3_171_235_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_171_235_0) (by decide))
private theorem hP_0_3_187_11 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_187.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_11 [rM_0_3_187_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_187_11_0) (by decide))
private theorem hP_0_3_187_27 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_187.values cT_0_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_27 [rM_0_3_187_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_187_27_0) (by decide))
private theorem hP_0_3_187_43 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_187.values cT_0_1_43.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_187_43
private theorem hP_0_3_187_59 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_187.values cT_0_1_59.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_187_59
private theorem hP_0_3_187_75 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_187.values cT_0_1_75.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_75 [rM_0_3_187_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_187_75_0) (by decide))
private theorem hP_0_3_187_91 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_187.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_187_91
private theorem hP_0_3_187_107 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_187.values cT_0_1_107.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_187_107
private theorem hP_0_3_187_123 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_187.values cT_0_1_123.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_187_123
private theorem hP_0_3_187_139 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_187.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_187_139
private theorem hP_0_3_187_155 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_187.values cT_0_1_155.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_155 [rM_0_3_187_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_187_155_0) (by decide))
private theorem hP_0_3_187_171 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_187.values cT_0_1_171.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_171 [rM_0_3_187_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_187_171_0) (by decide))
private theorem hP_0_3_187_219 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_187.values cT_0_1_219.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_187_219
private theorem hP_0_3_187_235 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_187.values cT_0_1_235.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_187_235
private theorem hP_0_3_203_11 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_203.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_11 [rM_0_3_203_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_203_11_0) (by decide))
private theorem hP_0_3_203_27 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_203.values cT_0_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_27 [rM_0_3_203_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_203_27_0) (by decide))
private theorem hP_0_3_203_43 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_203.values cT_0_1_43.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_203_43
private theorem hP_0_3_203_59 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_203.values cT_0_1_59.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_203_59
private theorem hP_0_3_203_75 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_203.values cT_0_1_75.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_75 [rM_0_3_203_75_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_203_75_0) (by decide))
private theorem hP_0_3_203_91 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_203.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_203_91
private theorem hP_0_3_203_107 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_203.values cT_0_1_107.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_203_107
private theorem hP_0_3_203_123 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_203.values cT_0_1_123.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_203_123
private theorem hP_0_3_203_139 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_203.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_203_139
private theorem hP_0_3_203_155 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_203.values cT_0_1_155.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_203_155
private theorem hP_0_3_203_171 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_203.values cT_0_1_171.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_171 [rM_0_3_203_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_203_171_0) (by decide))
private theorem hP_0_3_203_219 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_203.values cT_0_1_219.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_203_219
private theorem hP_0_3_203_235 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_203.values cT_0_1_235.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_203_235
private theorem hP_0_3_219_11 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_219.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_219 [rM_0_3_219_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_219_11_0) (by decide))
private theorem hP_0_3_219_43 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_219.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_219 [rM_0_3_219_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_219_43_0) (by decide))
private theorem hP_0_3_219_59 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_219.values cT_0_1_59.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_219 [rM_0_3_219_59_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_219_59_0) (by decide))
private theorem hP_0_3_219_91 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_219.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_219_91
private theorem hP_0_3_219_107 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_219.values cT_0_1_107.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_219_107
private theorem hP_0_3_219_139 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_219.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_219_139
private theorem hP_0_3_219_155 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_219.values cT_0_1_155.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_219 [rM_0_3_219_155_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_219_155_0) (by decide))
private theorem hP_0_3_219_235 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_219.values cT_0_1_235.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_219 [rM_0_3_219_235_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_219_235_0) (by decide))
private theorem hP_0_3_235_11 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_235.values cT_0_1_11.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_11 [rM_0_3_235_11_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_235_11_0) (by decide))
private theorem hP_0_3_235_27 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_235.values cT_0_1_27.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_27 [rM_0_3_235_27_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_235_27_0) (by decide))
private theorem hP_0_3_235_43 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_235.values cT_0_1_43.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_235 [rM_0_3_235_43_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_235_43_0) (by decide))
private theorem hP_0_3_235_59 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_235.values cT_0_1_59.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_235_59
private theorem hP_0_3_235_91 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_235.values cT_0_1_91.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_235_91
private theorem hP_0_3_235_107 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_235.values cT_0_1_107.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_235_107
private theorem hP_0_3_235_123 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_235.values cT_0_1_123.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_235_123
private theorem hP_0_3_235_139 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_235.values cT_0_1_139.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_235_139
private theorem hP_0_3_235_171 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_235.values cT_0_1_171.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_235 [rM_0_3_235_171_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_235_171_0) (by decide))
private theorem hP_0_3_235_219 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_235.values cT_0_1_219.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_235_219
def sbB_0_3_11 : Nat → List Nat
  | 11 => bT_0_1_11.values
  | 27 => bT_0_1_27.values
  | 43 => bT_0_1_43.values
  | 59 => bT_0_1_59.values
  | 75 => bT_0_1_75.values
  | 91 => bT_0_1_91.values
  | 107 => bT_0_1_107.values
  | 123 => bT_0_1_123.values
  | 139 => bT_0_1_139.values
  | 155 => bT_0_1_155.values
  | 171 => bT_0_1_171.values
  | 187 => bT_0_1_187.values
  | 203 => bT_0_1_203.values
  | 219 => bT_0_1_219.values
  | 235 => bT_0_1_235.values
  | _ => []
def sbC_0_3_11 : Nat → List Nat
  | 11 => cT_0_1_11.values
  | 27 => cT_0_1_27.values
  | 43 => cT_0_1_43.values
  | 59 => cT_0_1_59.values
  | 75 => cT_0_1_75.values
  | 91 => cT_0_1_91.values
  | 107 => cT_0_1_107.values
  | 123 => cT_0_1_123.values
  | 139 => cT_0_1_139.values
  | 155 => cT_0_1_155.values
  | 171 => cT_0_1_171.values
  | 219 => cT_0_1_219.values
  | 235 => cT_0_1_235.values
  | _ => []
theorem hSB_0_3_11 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 11) (hc16 : c % 16 = 11) (hA : IsABand 0 3 (a % 240) a) (hb : b ∈ sbB_0_3_11 (b % 240)) (hc : c ∈ sbC_0_3_11 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 3) (B := sbB_0_3_11) (C := sbC_0_3_11) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_3_11
  split
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_11_11
    · exact hP_0_3_11_27
    · exact hP_0_3_11_43
    · exact hP_0_3_11_59
    · exact hP_0_3_11_75
    · exact hP_0_3_11_91
    · exact hP_0_3_11_107
    · exact hP_0_3_11_123
    · exact hP_0_3_11_139
    · exact hP_0_3_11_155
    · exact hP_0_3_11_171
    · exact hP_0_3_11_219
    · exact hP_0_3_11_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_27_11
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_27_43
    · exact hP_0_3_27_59
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_27_91
    · exact hP_0_3_27_107
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_27_139
    · exact hP_0_3_27_155
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_27_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_43_11
    · exact hP_0_3_43_27
    · exact hP_0_3_43_43
    · exact hP_0_3_43_59
    · exact hP_0_3_43_75
    · exact hP_0_3_43_91
    · exact hP_0_3_43_107
    · exact hP_0_3_43_123
    · exact hP_0_3_43_139
    · exact hP_0_3_43_155
    · exact hP_0_3_43_171
    · exact hP_0_3_43_219
    · exact hP_0_3_43_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_59_11
    · exact hP_0_3_59_27
    · exact hP_0_3_59_43
    · exact hP_0_3_59_59
    · exact hP_0_3_59_75
    · exact hP_0_3_59_91
    · exact hP_0_3_59_107
    · exact hP_0_3_59_123
    · exact hP_0_3_59_139
    · exact hP_0_3_59_155
    · exact hP_0_3_59_171
    · exact hP_0_3_59_219
    · exact hP_0_3_59_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_75_11
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_75_43
    · exact hP_0_3_75_59
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_75_91
    · exact hP_0_3_75_107
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_75_139
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_91_11
    · exact hP_0_3_91_27
    · exact hP_0_3_91_43
    · exact hP_0_3_91_59
    · exact hP_0_3_91_75
    · exact hP_0_3_91_91
    · exact hP_0_3_91_107
    · exact hP_0_3_91_123
    · exact hP_0_3_91_139
    · exact hP_0_3_91_155
    · exact hP_0_3_91_171
    · exact hP_0_3_91_219
    · exact hP_0_3_91_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_107_11
    · exact hP_0_3_107_27
    · exact hP_0_3_107_43
    · exact hP_0_3_107_59
    · exact hP_0_3_107_75
    · exact hP_0_3_107_91
    · exact hP_0_3_107_107
    · exact hP_0_3_107_123
    · exact hP_0_3_107_139
    · exact hP_0_3_107_155
    · exact hP_0_3_107_171
    · exact hP_0_3_107_219
    · exact hP_0_3_107_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_123_11
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_123_43
    · exact hP_0_3_123_59
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_123_91
    · exact hP_0_3_123_107
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_123_139
    · exact hP_0_3_123_155
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_123_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_139_11
    · exact hP_0_3_139_27
    · exact hP_0_3_139_43
    · exact hP_0_3_139_59
    · exact hP_0_3_139_75
    · exact hP_0_3_139_91
    · exact hP_0_3_139_107
    · exact hP_0_3_139_123
    · exact hP_0_3_139_139
    · exact hP_0_3_139_155
    · exact hP_0_3_139_171
    · exact hP_0_3_139_219
    · exact hP_0_3_139_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_155_11
    · exact hP_0_3_155_27
    · exact hP_0_3_155_43
    · exact hP_0_3_155_59
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_155_91
    · exact hP_0_3_155_107
    · exact hP_0_3_155_123
    · exact hP_0_3_155_139
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_155_171
    · exact hP_0_3_155_219
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_171_11
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_171_43
    · exact hP_0_3_171_59
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_171_91
    · exact hP_0_3_171_107
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_171_139
    · exact hP_0_3_171_155
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_171_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_187_11
    · exact hP_0_3_187_27
    · exact hP_0_3_187_43
    · exact hP_0_3_187_59
    · exact hP_0_3_187_75
    · exact hP_0_3_187_91
    · exact hP_0_3_187_107
    · exact hP_0_3_187_123
    · exact hP_0_3_187_139
    · exact hP_0_3_187_155
    · exact hP_0_3_187_171
    · exact hP_0_3_187_219
    · exact hP_0_3_187_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_203_11
    · exact hP_0_3_203_27
    · exact hP_0_3_203_43
    · exact hP_0_3_203_59
    · exact hP_0_3_203_75
    · exact hP_0_3_203_91
    · exact hP_0_3_203_107
    · exact hP_0_3_203_123
    · exact hP_0_3_203_139
    · exact hP_0_3_203_155
    · exact hP_0_3_203_171
    · exact hP_0_3_203_219
    · exact hP_0_3_203_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_219_11
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_219_43
    · exact hP_0_3_219_59
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_219_91
    · exact hP_0_3_219_107
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_219_139
    · exact hP_0_3_219_155
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_219_235
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_11
    split
    · exact hP_0_3_235_11
    · exact hP_0_3_235_27
    · exact hP_0_3_235_43
    · exact hP_0_3_235_59
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_235_91
    · exact hP_0_3_235_107
    · exact hP_0_3_235_123
    · exact hP_0_3_235_139
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_235_171
    · exact hP_0_3_235_219
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
