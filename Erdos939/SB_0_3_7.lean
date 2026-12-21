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
public import Erdos939.BmBP_55
public import Erdos939.BmBP_56
public import Erdos939.BmBP_58
public import Erdos939.BmBP_60
public import Erdos939.BmBP_62
public import Erdos939.BmBP_64
public import Erdos939.BmBP_69
public import Erdos939.BmBP_71
public import Erdos939.BmBP_73
public import Erdos939.BmBP_74
public import Erdos939.BmB_0_1_135
public import Erdos939.BmCP_16
public import Erdos939.BmCP_18
public import Erdos939.BmCP_19
public import Erdos939.BmCP_20
public import Erdos939.BmCP_21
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
public import Erdos939.Dir_20
public import Erdos939.Dir_21
public import Erdos939.Dir_22
public import Erdos939.Dir_23
public import Erdos939.Dir_24
public import Erdos939.Dir_26
public import Erdos939.Dir_27
public import Erdos939.Dir_28
public import Erdos939.Dir_3
public import Erdos939.Dir_4
public import Erdos939.Dir_5
public import Erdos939.Dir_6
public import Erdos939.Dir_7
public import Erdos939.Dir_8
public import Erdos939.Mp_F_102
public import Erdos939.Mp_F_103
public import Erdos939.Mp_F_108
public import Erdos939.Mp_F_116
public import Erdos939.Mp_F_117
public import Erdos939.Mp_F_125
public import Erdos939.Mp_F_130
public import Erdos939.Mp_F_134
public import Erdos939.Mp_F_135
public import Erdos939.Mp_F_136
public import Erdos939.Mp_F_143
public import Erdos939.Mp_F_147
public import Erdos939.Mp_F_149
public import Erdos939.Mp_F_156
public import Erdos939.Mp_F_157
public import Erdos939.Mp_F_158
public import Erdos939.Mp_F_65
public import Erdos939.Mp_F_66
public import Erdos939.Mp_F_76
public import Erdos939.Mp_F_83
public import Erdos939.Mp_F_88
public import Erdos939.Mp_F_89
public import Erdos939.Mp_F_96
public import Erdos939.Mp_R_100
public import Erdos939.Mp_R_101
public import Erdos939.Mp_R_104
public import Erdos939.Mp_R_106
public import Erdos939.Mp_R_110
public import Erdos939.Mp_R_111
public import Erdos939.Mp_R_112
public import Erdos939.Mp_R_113
public import Erdos939.Mp_R_114
public import Erdos939.Mp_R_115
public import Erdos939.Mp_R_119
public import Erdos939.Mp_R_120
public import Erdos939.Mp_R_121
public import Erdos939.Mp_R_123
public import Erdos939.Mp_R_124
public import Erdos939.Mp_R_131
public import Erdos939.Mp_R_132
public import Erdos939.Mp_R_133
public import Erdos939.Mp_R_137
public import Erdos939.Mp_R_138
public import Erdos939.Mp_R_139
public import Erdos939.Mp_R_140
public import Erdos939.Mp_R_144
public import Erdos939.Mp_R_146
public import Erdos939.Mp_R_150
public import Erdos939.Mp_R_151
public import Erdos939.Mp_R_152
public import Erdos939.Mp_R_153
public import Erdos939.Mp_R_154
public import Erdos939.Mp_R_155
public import Erdos939.Mp_R_159
public import Erdos939.Mp_R_160
public import Erdos939.Mp_R_161
public import Erdos939.Mp_R_163
public import Erdos939.Mp_R_62
public import Erdos939.Mp_R_63
public import Erdos939.Mp_R_64
public import Erdos939.Mp_R_68
public import Erdos939.Mp_R_69
public import Erdos939.Mp_R_70
public import Erdos939.Mp_R_71
public import Erdos939.Mp_R_72
public import Erdos939.Mp_R_73
public import Erdos939.Mp_R_77
public import Erdos939.Mp_R_78
public import Erdos939.Mp_R_79
public import Erdos939.Mp_R_80
public import Erdos939.Mp_R_82
public import Erdos939.Mp_R_85
public import Erdos939.Mp_R_86
public import Erdos939.Mp_R_87
public import Erdos939.Mp_R_90
public import Erdos939.Mp_R_91
public import Erdos939.Mp_R_92
public import Erdos939.Mp_R_94
public import Erdos939.Mp_R_95
public import Erdos939.Mp_R_98

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_3_7_7 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_7.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_7 [rM_0_3_7_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_7_7_0) (by decide))
private theorem hP_0_3_7_23 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_7.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_7 [rM_0_3_7_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_7_23_0) (by decide))
private theorem hP_0_3_7_39 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_7.values cT_0_1_39.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_7 [rM_0_3_7_39_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_7_39_0) (by decide))
private theorem hP_0_3_7_55 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_7.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_7 [rM_0_3_7_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_7_55_0) (by decide))
private theorem hP_0_3_7_71 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_7.values cT_0_1_71.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_7 [rM_0_3_7_71_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_7_71_0) (by decide))
private theorem hP_0_3_7_87 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_7.values cT_0_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_7 [rM_0_3_7_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_7_87_0) (by decide))
private theorem hP_0_3_7_103 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_7.values cT_0_1_103.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_7 [rM_0_3_7_103_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_7_103_0) (by decide))
private theorem hP_0_3_7_135 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_7.values cT_0_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_7 [rM_0_3_7_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_7_135_0) (by decide))
private theorem hP_0_3_7_151 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_7.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_7_151
private theorem hP_0_3_7_183 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_7.values cT_0_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_7 [rM_0_3_7_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_7_183_0) (by decide))
private theorem hP_0_3_7_215 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_7.values cT_0_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_7 [rM_0_3_7_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_7_215_0) (by decide))
private theorem hP_0_3_7_231 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_7.values cT_0_1_231.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_7 [rM_0_3_7_231_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_7_231_0) (by decide))
private theorem hP_0_3_23_7 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_23.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_7 [rM_0_3_23_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_23_7_0) (by decide))
private theorem hP_0_3_23_23 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_23.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_23 [rM_0_3_23_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_23_23_0) (by decide))
private theorem hP_0_3_23_39 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_23.values cT_0_1_39.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_23 [rM_0_3_23_39_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_23_39_0) (by decide))
private theorem hP_0_3_23_55 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_23.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_23 [rM_0_3_23_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_23_55_0) (by decide))
private theorem hP_0_3_23_71 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_23.values cT_0_1_71.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_23 [rM_0_3_23_71_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_23_71_0) (by decide))
private theorem hP_0_3_23_87 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_23.values cT_0_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_23 [rM_0_3_23_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_23_87_0) (by decide))
private theorem hP_0_3_23_103 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_23.values cT_0_1_103.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_23 [rM_0_3_23_103_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_23_103_0) (by decide))
private theorem hP_0_3_23_135 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_23.values cT_0_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_23 [rM_0_3_23_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_23_135_0) (by decide))
private theorem hP_0_3_23_151 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_23.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_23_151
private theorem hP_0_3_23_183 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_23.values cT_0_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_23 [rM_0_3_23_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_23_183_0) (by decide))
private theorem hP_0_3_23_215 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_23.values cT_0_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_23 [rM_0_3_23_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_23_215_0) (by decide))
private theorem hP_0_3_23_231 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_23.values cT_0_1_231.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_23_231
private theorem hP_0_3_39_7 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_39.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_7 [rM_0_3_39_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_39_7_0) (by decide))
private theorem hP_0_3_39_23 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_39.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_39 [rM_0_3_39_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_39_23_0) (by decide))
private theorem hP_0_3_39_55 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_39.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_39 [rM_0_3_39_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_39_55_0) (by decide))
private theorem hP_0_3_39_71 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_39.values cT_0_1_71.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_39 [rM_0_3_39_71_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_39_71_0) (by decide))
private theorem hP_0_3_39_103 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_39.values cT_0_1_103.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_39 [rM_0_3_39_103_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_39_103_0) (by decide))
private theorem hP_0_3_39_151 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_39.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_39_151
private theorem hP_0_3_39_215 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_39.values cT_0_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_39 [rM_0_3_39_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_39_215_0) (by decide))
private theorem hP_0_3_55_7 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_55.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_55 [rM_0_3_55_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_55_7_0) (by decide))
private theorem hP_0_3_55_23 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_55.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_55 [rM_0_3_55_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_55_23_0) (by decide))
private theorem hP_0_3_55_39 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_55.values cT_0_1_39.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_55 [rM_0_3_55_39_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_55_39_0) (by decide))
private theorem hP_0_3_55_71 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_55.values cT_0_1_71.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_55 [rM_0_3_55_71_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_55_71_0) (by decide))
private theorem hP_0_3_55_87 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_55.values cT_0_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_55 [rM_0_3_55_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_55_87_0) (by decide))
private theorem hP_0_3_55_103 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_55.values cT_0_1_103.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_55 [rM_0_3_55_103_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_55_103_0) (by decide))
private theorem hP_0_3_55_151 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_55.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_55_151
private theorem hP_0_3_55_183 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_55.values cT_0_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_55 [rM_0_3_55_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_55_183_0) (by decide))
private theorem hP_0_3_55_231 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_55.values cT_0_1_231.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_55_231
private theorem hP_0_3_71_7 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_71.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_7 [rM_0_3_71_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_71_7_0) (by decide))
private theorem hP_0_3_71_23 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_71.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_23 [rM_0_3_71_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_71_23_0) (by decide))
private theorem hP_0_3_71_39 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_71.values cT_0_1_39.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_71 [rM_0_3_71_39_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_71_39_0) (by decide))
private theorem hP_0_3_71_55 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_71.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_55 [rM_0_3_71_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_71_55_0) (by decide))
private theorem hP_0_3_71_71 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_71.values cT_0_1_71.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_71_71
private theorem hP_0_3_71_87 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_71.values cT_0_1_87.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_87 [rM_0_3_71_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_71_87_0) (by decide))
private theorem hP_0_3_71_103 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_71.values cT_0_1_103.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_71_103
private theorem hP_0_3_71_135 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_71.values cT_0_1_135.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_135 [rM_0_3_71_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_71_135_0) (by decide))
private theorem hP_0_3_71_151 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_71.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_71_151
private theorem hP_0_3_71_183 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_71.values cT_0_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_71 [rM_0_3_71_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_71_183_0) (by decide))
private theorem hP_0_3_71_215 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_71.values cT_0_1_215.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_71_215
private theorem hP_0_3_71_231 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_71.values cT_0_1_231.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_71_231
private theorem hP_0_3_87_7 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_87.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_87 [rM_0_3_87_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_87_7_0) (by decide))
private theorem hP_0_3_87_23 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_87.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_87 [rM_0_3_87_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_87_23_0) (by decide))
private theorem hP_0_3_87_55 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_87.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_87 [rM_0_3_87_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_87_55_0) (by decide))
private theorem hP_0_3_87_71 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_87.values cT_0_1_71.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_87 [rM_0_3_87_71_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_87_71_0) (by decide))
private theorem hP_0_3_87_103 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_87.values cT_0_1_103.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_87 [rM_0_3_87_103_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_87_103_0) (by decide))
private theorem hP_0_3_87_151 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_87.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_87_151
private theorem hP_0_3_87_215 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_87.values cT_0_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_87 [rM_0_3_87_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_87_215_0) (by decide))
private theorem hP_0_3_103_7 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_103.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_7 [rM_0_3_103_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_103_7_0) (by decide))
private theorem hP_0_3_103_23 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_103.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_103 [rM_0_3_103_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_103_23_0) (by decide))
private theorem hP_0_3_103_39 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_103.values cT_0_1_39.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_103 [rM_0_3_103_39_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_103_39_0) (by decide))
private theorem hP_0_3_103_55 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_103.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_103 [rM_0_3_103_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_103_55_0) (by decide))
private theorem hP_0_3_103_71 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_103.values cT_0_1_71.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_103 [rM_0_3_103_71_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_103_71_0) (by decide))
private theorem hP_0_3_103_87 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_103.values cT_0_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_103 [rM_0_3_103_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_103_87_0) (by decide))
private theorem hP_0_3_103_103 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_103.values cT_0_1_103.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_103 [rM_0_3_103_103_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_103_103_0) (by decide))
private theorem hP_0_3_103_135 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_103.values cT_0_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_103 [rM_0_3_103_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_103_135_0) (by decide))
private theorem hP_0_3_103_151 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_103.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_103_151
private theorem hP_0_3_103_183 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_103.values cT_0_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_103 [rM_0_3_103_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_103_183_0) (by decide))
private theorem hP_0_3_103_215 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_103.values cT_0_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_103 [rM_0_3_103_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_103_215_0) (by decide))
private theorem hP_0_3_103_231 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_103.values cT_0_1_231.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_103_231
private theorem hP_0_3_119_7 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_119.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_7 [rM_0_3_119_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_119_7_0) (by decide))
private theorem hP_0_3_119_23 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_119.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_23 [rM_0_3_119_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_119_23_0) (by decide))
private theorem hP_0_3_119_39 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_119.values cT_0_1_39.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_119_39
private theorem hP_0_3_119_55 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_119.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_55 [rM_0_3_119_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_119_55_0) (by decide))
private theorem hP_0_3_119_71 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_119.values cT_0_1_71.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_119_71
private theorem hP_0_3_119_87 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_119.values cT_0_1_87.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_87 [rM_0_3_119_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_119_87_0) (by decide))
private theorem hP_0_3_119_103 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_119.values cT_0_1_103.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_119_103
private theorem hP_0_3_119_135 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_119.values cT_0_1_135.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_135 [rM_0_3_119_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_119_135_0) (by decide))
private theorem hP_0_3_119_151 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_119.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_119_151
private theorem hP_0_3_119_183 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_119.values cT_0_1_183.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_119_183
private theorem hP_0_3_119_215 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_119.values cT_0_1_215.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_119_215
private theorem hP_0_3_119_231 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_119.values cT_0_1_231.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_119_231
private theorem hP_0_3_135_7 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_135.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_135 [rM_0_3_135_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_135_7_0) (by decide))
private theorem hP_0_3_135_23 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_135.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_135 [rM_0_3_135_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_135_23_0) (by decide))
private theorem hP_0_3_135_71 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_135.values cT_0_1_71.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_135 [rM_0_3_135_71_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_135_71_0) (by decide))
private theorem hP_0_3_135_103 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_135.values cT_0_1_103.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_135 [rM_0_3_135_103_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_135_103_0) (by decide))
private theorem hP_0_3_135_151 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_135.values cT_0_1_151.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_135 [rM_0_3_135_151_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_135_151_0) (by decide))
private theorem hP_0_3_151_7 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_151.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_7 [rM_0_3_151_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_151_7_0) (by decide))
private theorem hP_0_3_151_23 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_151.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_23 [rM_0_3_151_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_151_23_0) (by decide))
private theorem hP_0_3_151_39 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_151.values cT_0_1_39.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_151_39
private theorem hP_0_3_151_55 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_151.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_55 [rM_0_3_151_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_151_55_0) (by decide))
private theorem hP_0_3_151_71 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_151.values cT_0_1_71.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_151_71
private theorem hP_0_3_151_87 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_151.values cT_0_1_87.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_87 [rM_0_3_151_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_151_87_0) (by decide))
private theorem hP_0_3_151_103 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_151.values cT_0_1_103.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_151_103
private theorem hP_0_3_151_135 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_151.values cT_0_1_135.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_135 [rM_0_3_151_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_151_135_0) (by decide))
private theorem hP_0_3_151_151 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_151.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_151_151
private theorem hP_0_3_151_183 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_151.values cT_0_1_183.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_151_183
private theorem hP_0_3_151_215 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_151.values cT_0_1_215.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_151_215
private theorem hP_0_3_151_231 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_151.values cT_0_1_231.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_151_231
private theorem hP_0_3_167_7 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_167.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_7 [rM_0_3_167_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_167_7_0) (by decide))
private theorem hP_0_3_167_23 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_167.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_23 [rM_0_3_167_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_167_23_0) (by decide))
private theorem hP_0_3_167_39 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_167.values cT_0_1_39.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_167 [rM_0_3_167_39_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_167_39_0) (by decide))
private theorem hP_0_3_167_55 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_167.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_55 [rM_0_3_167_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_167_55_0) (by decide))
private theorem hP_0_3_167_71 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_167.values cT_0_1_71.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_167_71
private theorem hP_0_3_167_87 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_167.values cT_0_1_87.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_87 [rM_0_3_167_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_167_87_0) (by decide))
private theorem hP_0_3_167_103 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_167.values cT_0_1_103.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_167_103
private theorem hP_0_3_167_135 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_167.values cT_0_1_135.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_167 [rM_0_3_167_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_167_135_0) (by decide))
private theorem hP_0_3_167_151 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_167.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_167_151
private theorem hP_0_3_167_183 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_167.values cT_0_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_167 [rM_0_3_167_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_167_183_0) (by decide))
private theorem hP_0_3_167_215 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_167.values cT_0_1_215.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_167_215
private theorem hP_0_3_167_231 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_167.values cT_0_1_231.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_167_231
private theorem hP_0_3_183_7 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_183.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_183 [rM_0_3_183_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_183_7_0) (by decide))
private theorem hP_0_3_183_23 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_183.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_183 [rM_0_3_183_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_183_23_0) (by decide))
private theorem hP_0_3_183_55 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_183.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_183 [rM_0_3_183_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_183_55_0) (by decide))
private theorem hP_0_3_183_71 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_183.values cT_0_1_71.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_183 [rM_0_3_183_71_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_183_71_0) (by decide))
private theorem hP_0_3_183_103 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_183.values cT_0_1_103.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_183 [rM_0_3_183_103_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_183_103_0) (by decide))
private theorem hP_0_3_183_151 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_183.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_183_151
private theorem hP_0_3_183_215 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_183.values cT_0_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_183 [rM_0_3_183_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_183_215_0) (by decide))
private theorem hP_0_3_199_7 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_199.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_7 [rM_0_3_199_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_199_7_0) (by decide))
private theorem hP_0_3_199_23 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_199.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_23 [rM_0_3_199_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_199_23_0) (by decide))
private theorem hP_0_3_199_39 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_199.values cT_0_1_39.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_199_39
private theorem hP_0_3_199_55 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_199.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_55 [rM_0_3_199_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_199_55_0) (by decide))
private theorem hP_0_3_199_71 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_199.values cT_0_1_71.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_199_71
private theorem hP_0_3_199_87 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_199.values cT_0_1_87.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_87 [rM_0_3_199_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_199_87_0) (by decide))
private theorem hP_0_3_199_103 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_199.values cT_0_1_103.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_199_103
private theorem hP_0_3_199_135 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_199.values cT_0_1_135.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_135 [rM_0_3_199_135_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_199_135_0) (by decide))
private theorem hP_0_3_199_151 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_199.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_199_151
private theorem hP_0_3_199_183 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_199.values cT_0_1_183.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_199_183
private theorem hP_0_3_199_215 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_199.values cT_0_1_215.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_199_215
private theorem hP_0_3_199_231 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_199.values cT_0_1_231.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_199_231
private theorem hP_0_3_215_7 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_215.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_7 [rM_0_3_215_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_215_7_0) (by decide))
private theorem hP_0_3_215_23 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_215.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_215 [rM_0_3_215_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_215_23_0) (by decide))
private theorem hP_0_3_215_39 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_215.values cT_0_1_39.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_215 [rM_0_3_215_39_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_215_39_0) (by decide))
private theorem hP_0_3_215_71 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_215.values cT_0_1_71.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_215 [rM_0_3_215_71_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_215_71_0) (by decide))
private theorem hP_0_3_215_87 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_215.values cT_0_1_87.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_215 [rM_0_3_215_87_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_215_87_0) (by decide))
private theorem hP_0_3_215_103 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_215.values cT_0_1_103.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_215 [rM_0_3_215_103_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_215_103_0) (by decide))
private theorem hP_0_3_215_151 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_215.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_215_151
private theorem hP_0_3_215_183 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_215.values cT_0_1_183.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_215 [rM_0_3_215_183_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_215_183_0) (by decide))
private theorem hP_0_3_215_231 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_215.values cT_0_1_231.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_215_231
private theorem hP_0_3_231_7 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_231.values cT_0_1_7.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_7 [rM_0_3_231_7_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_231_7_0) (by decide))
private theorem hP_0_3_231_23 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_231.values cT_0_1_23.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_231 [rM_0_3_231_23_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_231_23_0) (by decide))
private theorem hP_0_3_231_55 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_231.values cT_0_1_55.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_231 [rM_0_3_231_55_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_231_55_0) (by decide))
private theorem hP_0_3_231_71 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_231.values cT_0_1_71.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_231_71
private theorem hP_0_3_231_103 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_231.values cT_0_1_103.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_231 [rM_0_3_231_103_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_231_103_0) (by decide))
private theorem hP_0_3_231_151 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_231.values cT_0_1_151.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_231_151
private theorem hP_0_3_231_215 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_231.values cT_0_1_215.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_231 [rM_0_3_231_215_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_231_215_0) (by decide))
def sbB_0_3_7 : Nat → List Nat
  | 7 => bT_0_1_7.values
  | 23 => bT_0_1_23.values
  | 39 => bT_0_1_39.values
  | 55 => bT_0_1_55.values
  | 71 => bT_0_1_71.values
  | 87 => bT_0_1_87.values
  | 103 => bT_0_1_103.values
  | 119 => bT_0_1_119.values
  | 135 => bT_0_1_135.values
  | 151 => bT_0_1_151.values
  | 167 => bT_0_1_167.values
  | 183 => bT_0_1_183.values
  | 199 => bT_0_1_199.values
  | 215 => bT_0_1_215.values
  | 231 => bT_0_1_231.values
  | _ => []
def sbC_0_3_7 : Nat → List Nat
  | 7 => cT_0_1_7.values
  | 23 => cT_0_1_23.values
  | 39 => cT_0_1_39.values
  | 55 => cT_0_1_55.values
  | 71 => cT_0_1_71.values
  | 87 => cT_0_1_87.values
  | 103 => cT_0_1_103.values
  | 135 => cT_0_1_135.values
  | 151 => cT_0_1_151.values
  | 183 => cT_0_1_183.values
  | 215 => cT_0_1_215.values
  | 231 => cT_0_1_231.values
  | _ => []
theorem hSB_0_3_7 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 7) (hc16 : c % 16 = 7) (hA : IsABand 0 3 (a % 240) a) (hb : b ∈ sbB_0_3_7 (b % 240)) (hc : c ∈ sbC_0_3_7 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 3) (B := sbB_0_3_7) (C := sbC_0_3_7) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_3_7
  split
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_7_7
    · exact hP_0_3_7_23
    · exact hP_0_3_7_39
    · exact hP_0_3_7_55
    · exact hP_0_3_7_71
    · exact hP_0_3_7_87
    · exact hP_0_3_7_103
    · exact hP_0_3_7_135
    · exact hP_0_3_7_151
    · exact hP_0_3_7_183
    · exact hP_0_3_7_215
    · exact hP_0_3_7_231
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_23_7
    · exact hP_0_3_23_23
    · exact hP_0_3_23_39
    · exact hP_0_3_23_55
    · exact hP_0_3_23_71
    · exact hP_0_3_23_87
    · exact hP_0_3_23_103
    · exact hP_0_3_23_135
    · exact hP_0_3_23_151
    · exact hP_0_3_23_183
    · exact hP_0_3_23_215
    · exact hP_0_3_23_231
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_39_7
    · exact hP_0_3_39_23
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_39_55
    · exact hP_0_3_39_71
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_39_103
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_39_151
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_39_215
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_55_7
    · exact hP_0_3_55_23
    · exact hP_0_3_55_39
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_55_71
    · exact hP_0_3_55_87
    · exact hP_0_3_55_103
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_55_151
    · exact hP_0_3_55_183
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_55_231
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_71_7
    · exact hP_0_3_71_23
    · exact hP_0_3_71_39
    · exact hP_0_3_71_55
    · exact hP_0_3_71_71
    · exact hP_0_3_71_87
    · exact hP_0_3_71_103
    · exact hP_0_3_71_135
    · exact hP_0_3_71_151
    · exact hP_0_3_71_183
    · exact hP_0_3_71_215
    · exact hP_0_3_71_231
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_87_7
    · exact hP_0_3_87_23
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_87_55
    · exact hP_0_3_87_71
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_87_103
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_87_151
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_87_215
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_103_7
    · exact hP_0_3_103_23
    · exact hP_0_3_103_39
    · exact hP_0_3_103_55
    · exact hP_0_3_103_71
    · exact hP_0_3_103_87
    · exact hP_0_3_103_103
    · exact hP_0_3_103_135
    · exact hP_0_3_103_151
    · exact hP_0_3_103_183
    · exact hP_0_3_103_215
    · exact hP_0_3_103_231
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_119_7
    · exact hP_0_3_119_23
    · exact hP_0_3_119_39
    · exact hP_0_3_119_55
    · exact hP_0_3_119_71
    · exact hP_0_3_119_87
    · exact hP_0_3_119_103
    · exact hP_0_3_119_135
    · exact hP_0_3_119_151
    · exact hP_0_3_119_183
    · exact hP_0_3_119_215
    · exact hP_0_3_119_231
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_135_7
    · exact hP_0_3_135_23
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_135_71
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_135_103
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_135_151
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_151_7
    · exact hP_0_3_151_23
    · exact hP_0_3_151_39
    · exact hP_0_3_151_55
    · exact hP_0_3_151_71
    · exact hP_0_3_151_87
    · exact hP_0_3_151_103
    · exact hP_0_3_151_135
    · exact hP_0_3_151_151
    · exact hP_0_3_151_183
    · exact hP_0_3_151_215
    · exact hP_0_3_151_231
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_167_7
    · exact hP_0_3_167_23
    · exact hP_0_3_167_39
    · exact hP_0_3_167_55
    · exact hP_0_3_167_71
    · exact hP_0_3_167_87
    · exact hP_0_3_167_103
    · exact hP_0_3_167_135
    · exact hP_0_3_167_151
    · exact hP_0_3_167_183
    · exact hP_0_3_167_215
    · exact hP_0_3_167_231
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_183_7
    · exact hP_0_3_183_23
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_183_55
    · exact hP_0_3_183_71
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_183_103
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_183_151
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_183_215
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_199_7
    · exact hP_0_3_199_23
    · exact hP_0_3_199_39
    · exact hP_0_3_199_55
    · exact hP_0_3_199_71
    · exact hP_0_3_199_87
    · exact hP_0_3_199_103
    · exact hP_0_3_199_135
    · exact hP_0_3_199_151
    · exact hP_0_3_199_183
    · exact hP_0_3_199_215
    · exact hP_0_3_199_231
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_215_7
    · exact hP_0_3_215_23
    · exact hP_0_3_215_39
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_215_71
    · exact hP_0_3_215_87
    · exact hP_0_3_215_103
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_215_151
    · exact hP_0_3_215_183
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_215_231
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_7
    split
    · exact hP_0_3_231_7
    · exact hP_0_3_231_23
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_231_55
    · exact hP_0_3_231_71
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_231_103
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_231_151
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_231_215
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
