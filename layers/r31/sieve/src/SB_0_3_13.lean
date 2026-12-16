import ADefs
import AWrap_0_3
import BT_0_1_0
import BT_0_1_1
import BT_0_1_2
import BT_0_1_3
import BT_0_1_4
import BT_0_1_5
import BmBP_54
import BmBP_55
import BmBP_59
import BmBP_60
import BmBP_62
import BmBP_64
import BmBP_67
import BmBP_69
import BmBP_70
import BmBP_71
import BmBP_72
import BmBP_74
import BmB_0_1_125
import BmB_0_1_45
import BmCP_17
import BmCP_18
import BmCP_19
import BmCP_20
import CT_0_1_0
import CT_0_1_1
import CT_0_1_2
import CT_0_1_3
import Dir_10
import Dir_11
import Dir_12
import Dir_13
import Dir_14
import Dir_15
import Dir_16
import Dir_17
import Dir_18
import Dir_19
import Dir_20
import Dir_21
import Dir_22
import Dir_23
import Dir_24
import Dir_25
import Dir_26
import Dir_28
import Dir_3
import Dir_4
import Dir_5
import Dir_6
import Dir_7
import Dir_8
import Mp_F_102
import Mp_F_108
import Mp_F_117
import Mp_F_118
import Mp_F_125
import Mp_F_126
import Mp_F_129
import Mp_F_130
import Mp_F_134
import Mp_F_135
import Mp_F_143
import Mp_F_148
import Mp_F_149
import Mp_F_156
import Mp_F_157
import Mp_F_65
import Mp_F_67
import Mp_F_76
import Mp_F_83
import Mp_F_84
import Mp_F_88
import Mp_F_89
import Mp_F_96
import Mp_R_101
import Mp_R_105
import Mp_R_106
import Mp_R_109
import Mp_R_111
import Mp_R_112
import Mp_R_113
import Mp_R_114
import Mp_R_119
import Mp_R_120
import Mp_R_121
import Mp_R_122
import Mp_R_123
import Mp_R_124
import Mp_R_127
import Mp_R_128
import Mp_R_131
import Mp_R_133
import Mp_R_137
import Mp_R_138
import Mp_R_139
import Mp_R_140
import Mp_R_141
import Mp_R_144
import Mp_R_145
import Mp_R_146
import Mp_R_151
import Mp_R_152
import Mp_R_153
import Mp_R_155
import Mp_R_159
import Mp_R_161
import Mp_R_162
import Mp_R_163
import Mp_R_62
import Mp_R_63
import Mp_R_68
import Mp_R_69
import Mp_R_70
import Mp_R_71
import Mp_R_72
import Mp_R_73
import Mp_R_77
import Mp_R_79
import Mp_R_80
import Mp_R_81
import Mp_R_82
import Mp_R_85
import Mp_R_86
import Mp_R_87
import Mp_R_90
import Mp_R_91
import Mp_R_92
import Mp_R_93
import Mp_R_94
import Mp_R_95
import Mp_R_98
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_3_13_13 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_13.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_13 [rM_0_3_13_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_13_13_0) (by decide))
private theorem hP_0_3_13_29 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_13.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_13 [rM_0_3_13_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_13_29_0) (by decide))
private theorem hP_0_3_13_45 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_13.values cT_0_1_45.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_13 [rM_0_3_13_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_13_45_0) (by decide))
private theorem hP_0_3_13_61 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_13.values cT_0_1_61.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_13 [rM_0_3_13_61_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_13_61_0) (by decide))
private theorem hP_0_3_13_77 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_13.values cT_0_1_77.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_13 [rM_0_3_13_77_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_13_77_0) (by decide))
private theorem hP_0_3_13_93 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_13.values cT_0_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_13 [rM_0_3_13_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_13_93_0) (by decide))
private theorem hP_0_3_13_109 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_13.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_13_109
private theorem hP_0_3_13_125 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_13.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_13 [rM_0_3_13_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_13_125_0) (by decide))
private theorem hP_0_3_13_141 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_13.values cT_0_1_141.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_13 [rM_0_3_13_141_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_13_141_0) (by decide))
private theorem hP_0_3_13_189 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_13.values cT_0_1_189.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_13 [rM_0_3_13_189_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_13_189_0) (by decide))
private theorem hP_0_3_13_205 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_13.values cT_0_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_13 [rM_0_3_13_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_13_205_0) (by decide))
private theorem hP_0_3_29_13 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_29.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_13 [rM_0_3_29_13_0,rM_0_3_29_13_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_0_3_29_13_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_0_3_29_13_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_0_3_29_29 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_29.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_29 [rM_0_3_29_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_29_29_0) (by decide))
private theorem hP_0_3_29_45 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_29.values cT_0_1_45.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_29 [rM_0_3_29_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_29_45_0) (by decide))
private theorem hP_0_3_29_61 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_29.values cT_0_1_61.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_29_61
private theorem hP_0_3_29_77 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_29.values cT_0_1_77.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_29_77
private theorem hP_0_3_29_93 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_29.values cT_0_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_29 [rM_0_3_29_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_29_93_0) (by decide))
private theorem hP_0_3_29_109 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_29.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_29_109
private theorem hP_0_3_29_125 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_29.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_125 [rM_0_3_29_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_29_125_0) (by decide))
private theorem hP_0_3_29_141 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_29.values cT_0_1_141.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_29_141
private theorem hP_0_3_29_189 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_29.values cT_0_1_189.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_29 [rM_0_3_29_189_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_29_189_0) (by decide))
private theorem hP_0_3_29_205 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_29.values cT_0_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_29 [rM_0_3_29_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_29_205_0) (by decide))
private theorem hP_0_3_45_13 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_45.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_45 [rM_0_3_45_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_45_13_0) (by decide))
private theorem hP_0_3_45_29 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_45.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_45 [rM_0_3_45_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_45_29_0) (by decide))
private theorem hP_0_3_45_61 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_45.values cT_0_1_61.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_45 [rM_0_3_45_61_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_45_61_0) (by decide))
private theorem hP_0_3_45_77 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_45.values cT_0_1_77.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_45 [rM_0_3_45_77_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_45_77_0) (by decide))
private theorem hP_0_3_45_109 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_45.values cT_0_1_109.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_45 [rM_0_3_45_109_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_45_109_0) (by decide))
private theorem hP_0_3_61_13 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_61.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_13 [rM_0_3_61_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_61_13_0) (by decide))
private theorem hP_0_3_61_29 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_61.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_61 [rM_0_3_61_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_61_29_0) (by decide))
private theorem hP_0_3_61_45 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_61.values cT_0_1_45.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_45 [rM_0_3_61_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_61_45_0) (by decide))
private theorem hP_0_3_61_61 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_61.values cT_0_1_61.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_61_61
private theorem hP_0_3_61_77 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_61.values cT_0_1_77.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_61_77
private theorem hP_0_3_61_93 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_61.values cT_0_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_61 [rM_0_3_61_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_61_93_0) (by decide))
private theorem hP_0_3_61_109 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_61.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_61_109
private theorem hP_0_3_61_125 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_61.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_125 [rM_0_3_61_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_61_125_0) (by decide))
private theorem hP_0_3_61_141 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_61.values cT_0_1_141.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_61_141
private theorem hP_0_3_61_189 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_61.values cT_0_1_189.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_61_189
private theorem hP_0_3_61_205 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_61.values cT_0_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_61 [rM_0_3_61_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_61_205_0) (by decide))
private theorem hP_0_3_77_13 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_77.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_13 [rM_0_3_77_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_77_13_0) (by decide))
private theorem hP_0_3_77_29 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_77.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_77 [rM_0_3_77_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_77_29_0) (by decide))
private theorem hP_0_3_77_45 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_77.values cT_0_1_45.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_45 [rM_0_3_77_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_77_45_0) (by decide))
private theorem hP_0_3_77_61 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_77.values cT_0_1_61.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_77_61
private theorem hP_0_3_77_77 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_77.values cT_0_1_77.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_77_77
private theorem hP_0_3_77_93 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_77.values cT_0_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_77 [rM_0_3_77_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_77_93_0) (by decide))
private theorem hP_0_3_77_109 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_77.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_77_109
private theorem hP_0_3_77_125 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_77.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_125 [rM_0_3_77_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_77_125_0) (by decide))
private theorem hP_0_3_77_141 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_77.values cT_0_1_141.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_77_141
private theorem hP_0_3_77_189 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_77.values cT_0_1_189.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_77 [rM_0_3_77_189_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_77_189_0) (by decide))
private theorem hP_0_3_77_205 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_77.values cT_0_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_77 [rM_0_3_77_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_77_205_0) (by decide))
private theorem hP_0_3_93_13 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_93.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_93 [rM_0_3_93_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_93_13_0) (by decide))
private theorem hP_0_3_93_29 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_93.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_93 [rM_0_3_93_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_93_29_0) (by decide))
private theorem hP_0_3_93_61 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_93.values cT_0_1_61.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_93 [rM_0_3_93_61_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_93_61_0) (by decide))
private theorem hP_0_3_93_77 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_93.values cT_0_1_77.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_93 [rM_0_3_93_77_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_93_77_0) (by decide))
private theorem hP_0_3_93_109 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_93.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_93_109
private theorem hP_0_3_93_125 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_93.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_93 [rM_0_3_93_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_93_125_0) (by decide))
private theorem hP_0_3_93_205 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_93.values cT_0_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_93 [rM_0_3_93_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_93_205_0) (by decide))
private theorem hP_0_3_109_13 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_109.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_13 [rM_0_3_109_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_109_13_0) (by decide))
private theorem hP_0_3_109_29 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_109.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_29 [rM_0_3_109_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_109_29_0) (by decide))
private theorem hP_0_3_109_45 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_109.values cT_0_1_45.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_45 [rM_0_3_109_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_109_45_0) (by decide))
private theorem hP_0_3_109_61 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_109.values cT_0_1_61.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_109_61
private theorem hP_0_3_109_77 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_109.values cT_0_1_77.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_109_77
private theorem hP_0_3_109_93 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_109.values cT_0_1_93.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_93 [rM_0_3_109_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_109_93_0) (by decide))
private theorem hP_0_3_109_109 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_109.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_109_109
private theorem hP_0_3_109_125 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_109.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_125 [rM_0_3_109_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_109_125_0) (by decide))
private theorem hP_0_3_109_141 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_109.values cT_0_1_141.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_109_141
private theorem hP_0_3_109_189 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_109.values cT_0_1_189.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_109_189
private theorem hP_0_3_109_205 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_109.values cT_0_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_109 [rM_0_3_109_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_109_205_0) (by decide))
private theorem hP_0_3_125_13 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_125.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_125 [rM_0_3_125_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_125_13_0) (by decide))
private theorem hP_0_3_125_29 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_125.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_125 [rM_0_3_125_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_125_29_0) (by decide))
private theorem hP_0_3_125_61 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_125.values cT_0_1_61.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_125 [rM_0_3_125_61_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_125_61_0) (by decide))
private theorem hP_0_3_125_77 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_125.values cT_0_1_77.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_125 [rM_0_3_125_77_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_125_77_0) (by decide))
private theorem hP_0_3_125_93 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_125.values cT_0_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_125 [rM_0_3_125_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_125_93_0) (by decide))
private theorem hP_0_3_125_109 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_125.values cT_0_1_109.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_125 [rM_0_3_125_109_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_125_109_0) (by decide))
private theorem hP_0_3_125_141 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_125.values cT_0_1_141.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_125 [rM_0_3_125_141_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_125_141_0) (by decide))
private theorem hP_0_3_125_189 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_125.values cT_0_1_189.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_125 [rM_0_3_125_189_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_125_189_0) (by decide))
private theorem hP_0_3_141_13 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_141.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_141 [rM_0_3_141_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_141_13_0) (by decide))
private theorem hP_0_3_141_29 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_141.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_141 [rM_0_3_141_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_141_29_0) (by decide))
private theorem hP_0_3_141_61 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_141.values cT_0_1_61.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_141 [rM_0_3_141_61_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_141_61_0) (by decide))
private theorem hP_0_3_141_77 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_141.values cT_0_1_77.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_141_77
private theorem hP_0_3_141_109 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_141.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_141_109
private theorem hP_0_3_141_125 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_141.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_141 [rM_0_3_141_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_141_125_0) (by decide))
private theorem hP_0_3_141_205 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_141.values cT_0_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_141 [rM_0_3_141_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_141_205_0) (by decide))
private theorem hP_0_3_157_13 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_157.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_13 [rM_0_3_157_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_157_13_0) (by decide))
private theorem hP_0_3_157_29 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_157.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_157 [rM_0_3_157_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_157_29_0) (by decide))
private theorem hP_0_3_157_45 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_157.values cT_0_1_45.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_45 [rM_0_3_157_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_157_45_0) (by decide))
private theorem hP_0_3_157_61 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_157.values cT_0_1_61.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_157_61
private theorem hP_0_3_157_77 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_157.values cT_0_1_77.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_157_77
private theorem hP_0_3_157_93 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_157.values cT_0_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_157 [rM_0_3_157_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_157_93_0) (by decide))
private theorem hP_0_3_157_109 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_157.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_157_109
private theorem hP_0_3_157_125 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_157.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_125 [rM_0_3_157_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_157_125_0) (by decide))
private theorem hP_0_3_157_141 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_157.values cT_0_1_141.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_157_141
private theorem hP_0_3_157_189 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_157.values cT_0_1_189.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_157 [rM_0_3_157_189_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_157_189_0) (by decide))
private theorem hP_0_3_157_205 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_157.values cT_0_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_157 [rM_0_3_157_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_157_205_0) (by decide))
private theorem hP_0_3_173_13 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_173.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_13 [rM_0_3_173_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_173_13_0) (by decide))
private theorem hP_0_3_173_29 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_173.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_29 [rM_0_3_173_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_173_29_0) (by decide))
private theorem hP_0_3_173_45 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_173.values cT_0_1_45.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_45 [rM_0_3_173_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_173_45_0) (by decide))
private theorem hP_0_3_173_61 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_173.values cT_0_1_61.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_173_61
private theorem hP_0_3_173_77 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_173.values cT_0_1_77.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_173_77
private theorem hP_0_3_173_93 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_173.values cT_0_1_93.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_93 [rM_0_3_173_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_173_93_0) (by decide))
private theorem hP_0_3_173_109 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_173.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_173_109
private theorem hP_0_3_173_125 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_173.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_125 [rM_0_3_173_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_173_125_0) (by decide))
private theorem hP_0_3_173_141 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_173.values cT_0_1_141.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_173_141
private theorem hP_0_3_173_189 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_173.values cT_0_1_189.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_173_189
private theorem hP_0_3_173_205 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_173.values cT_0_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_173 [rM_0_3_173_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_173_205_0) (by decide))
private theorem hP_0_3_189_13 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_189.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_189 [rM_0_3_189_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_189_13_0) (by decide))
private theorem hP_0_3_189_29 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_189.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_189 [rM_0_3_189_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_189_29_0) (by decide))
private theorem hP_0_3_189_61 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_189.values cT_0_1_61.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_189 [rM_0_3_189_61_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_189_61_0) (by decide))
private theorem hP_0_3_189_77 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_189.values cT_0_1_77.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_189 [rM_0_3_189_77_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_189_77_0) (by decide))
private theorem hP_0_3_189_109 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_189.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_189_109
private theorem hP_0_3_189_125 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_189.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_189 [rM_0_3_189_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_189_125_0) (by decide))
private theorem hP_0_3_189_205 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_189.values cT_0_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_189 [rM_0_3_189_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_189_205_0) (by decide))
private theorem hP_0_3_205_13 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_205.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_205 [rM_0_3_205_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_205_13_0) (by decide))
private theorem hP_0_3_205_29 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_205.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_205 [rM_0_3_205_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_205_29_0) (by decide))
private theorem hP_0_3_205_61 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_205.values cT_0_1_61.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_205 [rM_0_3_205_61_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_205_61_0) (by decide))
private theorem hP_0_3_205_77 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_205.values cT_0_1_77.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_205_77
private theorem hP_0_3_205_93 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_205.values cT_0_1_93.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_205 [rM_0_3_205_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_205_93_0) (by decide))
private theorem hP_0_3_205_109 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_205.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_205_109
private theorem hP_0_3_205_141 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_205.values cT_0_1_141.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_205_141
private theorem hP_0_3_205_189 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_205.values cT_0_1_189.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_205 [rM_0_3_205_189_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_205_189_0) (by decide))
private theorem hP_0_3_221_13 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_221.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_13 [rM_0_3_221_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_221_13_0) (by decide))
private theorem hP_0_3_221_29 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_221.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_29 [rM_0_3_221_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_221_29_0) (by decide))
private theorem hP_0_3_221_45 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_221.values cT_0_1_45.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_45 [rM_0_3_221_45_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_221_45_0) (by decide))
private theorem hP_0_3_221_61 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_221.values cT_0_1_61.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_221_61
private theorem hP_0_3_221_77 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_221.values cT_0_1_77.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_221_77
private theorem hP_0_3_221_93 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_221.values cT_0_1_93.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_93 [rM_0_3_221_93_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_221_93_0) (by decide))
private theorem hP_0_3_221_109 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_221.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_221_109
private theorem hP_0_3_221_125 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_221.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_125 [rM_0_3_221_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_221_125_0) (by decide))
private theorem hP_0_3_221_141 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_221.values cT_0_1_141.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_221_141
private theorem hP_0_3_221_189 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_221.values cT_0_1_189.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_221_189
private theorem hP_0_3_221_205 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_221.values cT_0_1_205.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_221_205
private theorem hP_0_3_237_13 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_237.values cT_0_1_13.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_13 [rM_0_3_237_13_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_237_13_0) (by decide))
private theorem hP_0_3_237_29 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_237.values cT_0_1_29.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_237 [rM_0_3_237_29_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_237_29_0) (by decide))
private theorem hP_0_3_237_61 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_237.values cT_0_1_61.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_237_61
private theorem hP_0_3_237_77 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_237.values cT_0_1_77.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_237_77
private theorem hP_0_3_237_109 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_237.values cT_0_1_109.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_237_109
private theorem hP_0_3_237_125 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_237.values cT_0_1_125.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_125 [rM_0_3_237_125_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_237_125_0) (by decide))
private theorem hP_0_3_237_205 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_237.values cT_0_1_205.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_237 [rM_0_3_237_205_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_237_205_0) (by decide))
def sbB_0_3_13 : Nat → List Nat
  | 13 => bT_0_1_13.values
  | 29 => bT_0_1_29.values
  | 45 => bT_0_1_45.values
  | 61 => bT_0_1_61.values
  | 77 => bT_0_1_77.values
  | 93 => bT_0_1_93.values
  | 109 => bT_0_1_109.values
  | 125 => bT_0_1_125.values
  | 141 => bT_0_1_141.values
  | 157 => bT_0_1_157.values
  | 173 => bT_0_1_173.values
  | 189 => bT_0_1_189.values
  | 205 => bT_0_1_205.values
  | 221 => bT_0_1_221.values
  | 237 => bT_0_1_237.values
  | _ => []
def sbC_0_3_13 : Nat → List Nat
  | 13 => cT_0_1_13.values
  | 29 => cT_0_1_29.values
  | 45 => cT_0_1_45.values
  | 61 => cT_0_1_61.values
  | 77 => cT_0_1_77.values
  | 93 => cT_0_1_93.values
  | 109 => cT_0_1_109.values
  | 125 => cT_0_1_125.values
  | 141 => cT_0_1_141.values
  | 189 => cT_0_1_189.values
  | 205 => cT_0_1_205.values
  | _ => []
theorem hSB_0_3_13 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 13) (hc16 : c % 16 = 13) (hA : IsABand 0 3 (a % 240) a) (hb : b ∈ sbB_0_3_13 (b % 240)) (hc : c ∈ sbC_0_3_13 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 3) (B := sbB_0_3_13) (C := sbC_0_3_13) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_3_13
  split
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_13_13
    · exact hP_0_3_13_29
    · exact hP_0_3_13_45
    · exact hP_0_3_13_61
    · exact hP_0_3_13_77
    · exact hP_0_3_13_93
    · exact hP_0_3_13_109
    · exact hP_0_3_13_125
    · exact hP_0_3_13_141
    · exact hP_0_3_13_189
    · exact hP_0_3_13_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_29_13
    · exact hP_0_3_29_29
    · exact hP_0_3_29_45
    · exact hP_0_3_29_61
    · exact hP_0_3_29_77
    · exact hP_0_3_29_93
    · exact hP_0_3_29_109
    · exact hP_0_3_29_125
    · exact hP_0_3_29_141
    · exact hP_0_3_29_189
    · exact hP_0_3_29_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_45_13
    · exact hP_0_3_45_29
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_45_61
    · exact hP_0_3_45_77
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_45_109
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_61_13
    · exact hP_0_3_61_29
    · exact hP_0_3_61_45
    · exact hP_0_3_61_61
    · exact hP_0_3_61_77
    · exact hP_0_3_61_93
    · exact hP_0_3_61_109
    · exact hP_0_3_61_125
    · exact hP_0_3_61_141
    · exact hP_0_3_61_189
    · exact hP_0_3_61_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_77_13
    · exact hP_0_3_77_29
    · exact hP_0_3_77_45
    · exact hP_0_3_77_61
    · exact hP_0_3_77_77
    · exact hP_0_3_77_93
    · exact hP_0_3_77_109
    · exact hP_0_3_77_125
    · exact hP_0_3_77_141
    · exact hP_0_3_77_189
    · exact hP_0_3_77_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_93_13
    · exact hP_0_3_93_29
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_93_61
    · exact hP_0_3_93_77
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_93_109
    · exact hP_0_3_93_125
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_93_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_109_13
    · exact hP_0_3_109_29
    · exact hP_0_3_109_45
    · exact hP_0_3_109_61
    · exact hP_0_3_109_77
    · exact hP_0_3_109_93
    · exact hP_0_3_109_109
    · exact hP_0_3_109_125
    · exact hP_0_3_109_141
    · exact hP_0_3_109_189
    · exact hP_0_3_109_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_125_13
    · exact hP_0_3_125_29
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_125_61
    · exact hP_0_3_125_77
    · exact hP_0_3_125_93
    · exact hP_0_3_125_109
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_125_141
    · exact hP_0_3_125_189
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_141_13
    · exact hP_0_3_141_29
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_141_61
    · exact hP_0_3_141_77
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_141_109
    · exact hP_0_3_141_125
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_141_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_157_13
    · exact hP_0_3_157_29
    · exact hP_0_3_157_45
    · exact hP_0_3_157_61
    · exact hP_0_3_157_77
    · exact hP_0_3_157_93
    · exact hP_0_3_157_109
    · exact hP_0_3_157_125
    · exact hP_0_3_157_141
    · exact hP_0_3_157_189
    · exact hP_0_3_157_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_173_13
    · exact hP_0_3_173_29
    · exact hP_0_3_173_45
    · exact hP_0_3_173_61
    · exact hP_0_3_173_77
    · exact hP_0_3_173_93
    · exact hP_0_3_173_109
    · exact hP_0_3_173_125
    · exact hP_0_3_173_141
    · exact hP_0_3_173_189
    · exact hP_0_3_173_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_189_13
    · exact hP_0_3_189_29
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_189_61
    · exact hP_0_3_189_77
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_189_109
    · exact hP_0_3_189_125
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_189_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_205_13
    · exact hP_0_3_205_29
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_205_61
    · exact hP_0_3_205_77
    · exact hP_0_3_205_93
    · exact hP_0_3_205_109
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_205_141
    · exact hP_0_3_205_189
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_221_13
    · exact hP_0_3_221_29
    · exact hP_0_3_221_45
    · exact hP_0_3_221_61
    · exact hP_0_3_221_77
    · exact hP_0_3_221_93
    · exact hP_0_3_221_109
    · exact hP_0_3_221_125
    · exact hP_0_3_221_141
    · exact hP_0_3_221_189
    · exact hP_0_3_221_205
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_13
    split
    · exact hP_0_3_237_13
    · exact hP_0_3_237_29
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_237_61
    · exact hP_0_3_237_77
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_237_109
    · exact hP_0_3_237_125
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_237_205
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
