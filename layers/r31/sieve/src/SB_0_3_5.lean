import ADefs
import AWrap_0_3
import BT_0_1_0
import BT_0_1_1
import BT_0_1_2
import BT_0_1_3
import BT_0_1_4
import BT_0_1_5
import BmBP_54
import BmBP_56
import BmBP_58
import BmBP_60
import BmBP_61
import BmBP_63
import BmBP_65
import BmBP_66
import BmBP_68
import BmBP_72
import BmB_0_1_165
import BmB_0_1_5
import BmCP_16
import BmCP_18
import BmCP_21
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
import Dir_27
import Dir_28
import Dir_3
import Dir_4
import Dir_5
import Dir_6
import Dir_7
import Dir_8
import Dir_9
import Mp_F_102
import Mp_F_107
import Mp_F_108
import Mp_F_116
import Mp_F_117
import Mp_F_125
import Mp_F_129
import Mp_F_134
import Mp_F_136
import Mp_F_143
import Mp_F_147
import Mp_F_149
import Mp_F_156
import Mp_F_158
import Mp_F_66
import Mp_F_75
import Mp_F_76
import Mp_F_83
import Mp_F_88
import Mp_F_89
import Mp_F_96
import Mp_R_101
import Mp_R_104
import Mp_R_109
import Mp_R_113
import Mp_R_114
import Mp_R_119
import Mp_R_122
import Mp_R_123
import Mp_R_128
import Mp_R_132
import Mp_R_138
import Mp_R_139
import Mp_R_141
import Mp_R_145
import Mp_R_150
import Mp_R_151
import Mp_R_152
import Mp_R_153
import Mp_R_154
import Mp_R_159
import Mp_R_160
import Mp_R_63
import Mp_R_68
import Mp_R_69
import Mp_R_70
import Mp_R_71
import Mp_R_77
import Mp_R_78
import Mp_R_80
import Mp_R_85
import Mp_R_86
import Mp_R_90
import Mp_R_91
import Mp_R_95
import Mp_R_99
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_3_5_21 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_5.values cT_0_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_5 [rM_0_3_5_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_5_21_0) (by decide))
private theorem hP_0_3_5_37 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_5.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_5 [rM_0_3_5_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_5_37_0) (by decide))
private theorem hP_0_3_5_53 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_5.values cT_0_1_53.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_5 [rM_0_3_5_53_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_5_53_0) (by decide))
private theorem hP_0_3_5_69 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_5.values cT_0_1_69.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_5 [rM_0_3_5_69_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_5_69_0) (by decide))
private theorem hP_0_3_5_101 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_5.values cT_0_1_101.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_5 [rM_0_3_5_101_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_5_101_0) (by decide))
private theorem hP_0_3_5_117 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_5.values cT_0_1_117.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_5 [rM_0_3_5_117_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_5_117_0) (by decide))
private theorem hP_0_3_5_133 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_5.values cT_0_1_133.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_5 [rM_0_3_5_133_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_5_133_0) (by decide))
private theorem hP_0_3_5_213 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_5.values cT_0_1_213.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_5 [rM_0_3_5_213_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_5_213_0) (by decide))
private theorem hP_0_3_21_5 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_21.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_21_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_21_5_0) (by decide))
private theorem hP_0_3_21_37 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_21.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_21 [rM_0_3_21_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_21_37_0) (by decide))
private theorem hP_0_3_21_53 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_21.values cT_0_1_53.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_21 [rM_0_3_21_53_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_21_53_0) (by decide))
private theorem hP_0_3_21_85 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_21.values cT_0_1_85.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_21 [rM_0_3_21_85_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_21_85_0) (by decide))
private theorem hP_0_3_21_101 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_21.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_21_101
private theorem hP_0_3_21_133 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_21.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_21_133
private theorem hP_0_3_37_5 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_37.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_37_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_37_5_0) (by decide))
private theorem hP_0_3_37_21 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_37.values cT_0_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_37 [rM_0_3_37_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_37_21_0) (by decide))
private theorem hP_0_3_37_37 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_37.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_37 [rM_0_3_37_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_37_37_0) (by decide))
private theorem hP_0_3_37_53 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_37.values cT_0_1_53.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_37 [rM_0_3_37_53_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_37_53_0) (by decide))
private theorem hP_0_3_37_69 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_37.values cT_0_1_69.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_37_69
private theorem hP_0_3_37_85 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_37.values cT_0_1_85.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_37 [rM_0_3_37_85_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_37_85_0) (by decide))
private theorem hP_0_3_37_101 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_37.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_37_101
private theorem hP_0_3_37_117 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_37.values cT_0_1_117.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_37 [rM_0_3_37_117_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_37_117_0) (by decide))
private theorem hP_0_3_37_133 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_37.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_37_133
private theorem hP_0_3_37_165 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_37.values cT_0_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_165 [rM_0_3_37_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_37_165_0) (by decide))
private theorem hP_0_3_37_213 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_37.values cT_0_1_213.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_37_213
private theorem hP_0_3_53_5 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_53.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_53_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_53_5_0) (by decide))
private theorem hP_0_3_53_21 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_53.values cT_0_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_53 [rM_0_3_53_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_53_21_0) (by decide))
private theorem hP_0_3_53_37 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_53.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_53 [rM_0_3_53_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_53_37_0) (by decide))
private theorem hP_0_3_53_53 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_53.values cT_0_1_53.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_53_53
private theorem hP_0_3_53_69 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_53.values cT_0_1_69.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_53_69
private theorem hP_0_3_53_85 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_53.values cT_0_1_85.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_53_85
private theorem hP_0_3_53_101 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_53.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_53_101
private theorem hP_0_3_53_117 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_53.values cT_0_1_117.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_53_117
private theorem hP_0_3_53_133 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_53.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_53_133
private theorem hP_0_3_53_165 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_53.values cT_0_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_165 [rM_0_3_53_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_53_165_0) (by decide))
private theorem hP_0_3_53_213 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_53.values cT_0_1_213.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_53_213
private theorem hP_0_3_69_5 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_69.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_69_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_69_5_0) (by decide))
private theorem hP_0_3_69_37 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_69.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_69 [rM_0_3_69_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_69_37_0) (by decide))
private theorem hP_0_3_69_53 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_69.values cT_0_1_53.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_69 [rM_0_3_69_53_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_69_53_0) (by decide))
private theorem hP_0_3_69_85 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_69.values cT_0_1_85.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_69 [rM_0_3_69_85_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_69_85_0) (by decide))
private theorem hP_0_3_69_101 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_69.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_69_101
private theorem hP_0_3_69_133 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_69.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_69_133
private theorem hP_0_3_85_21 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_85.values cT_0_1_21.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_85 [rM_0_3_85_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_85_21_0) (by decide))
private theorem hP_0_3_85_37 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_85.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_85 [rM_0_3_85_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_85_37_0) (by decide))
private theorem hP_0_3_85_53 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_85.values cT_0_1_53.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_85 [rM_0_3_85_53_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_85_53_0) (by decide))
private theorem hP_0_3_85_69 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_85.values cT_0_1_69.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_85_69
private theorem hP_0_3_85_101 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_85.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_85_101
private theorem hP_0_3_85_117 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_85.values cT_0_1_117.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_85 [rM_0_3_85_117_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_85_117_0) (by decide))
private theorem hP_0_3_85_133 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_85.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_85_133
private theorem hP_0_3_85_213 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_85.values cT_0_1_213.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_85_213
private theorem hP_0_3_101_5 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_101.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_101_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_101_5_0) (by decide))
private theorem hP_0_3_101_21 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_101.values cT_0_1_21.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_21 [rM_0_3_101_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_101_21_0) (by decide))
private theorem hP_0_3_101_37 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_101.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_101 [rM_0_3_101_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_101_37_0) (by decide))
private theorem hP_0_3_101_53 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_101.values cT_0_1_53.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_101_53
private theorem hP_0_3_101_69 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_101.values cT_0_1_69.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_101_69
private theorem hP_0_3_101_85 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_101.values cT_0_1_85.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_101_85
private theorem hP_0_3_101_101 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_101.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_101_101
private theorem hP_0_3_101_117 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_101.values cT_0_1_117.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_101_117
private theorem hP_0_3_101_133 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_101.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_101_133
private theorem hP_0_3_101_165 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_101.values cT_0_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_165 [rM_0_3_101_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_101_165_0) (by decide))
private theorem hP_0_3_101_213 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_101.values cT_0_1_213.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_101_213
private theorem hP_0_3_117_5 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_117.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_117_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_117_5_0) (by decide))
private theorem hP_0_3_117_37 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_117.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_117 [rM_0_3_117_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_117_37_0) (by decide))
private theorem hP_0_3_117_53 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_117.values cT_0_1_53.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_117 [rM_0_3_117_53_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_117_53_0) (by decide))
private theorem hP_0_3_117_85 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_117.values cT_0_1_85.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_117 [rM_0_3_117_85_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_117_85_0) (by decide))
private theorem hP_0_3_117_101 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_117.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_117_101
private theorem hP_0_3_117_133 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_117.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_117_133
private theorem hP_0_3_133_5 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_133.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_133_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_133_5_0) (by decide))
private theorem hP_0_3_133_21 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_133.values cT_0_1_21.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_21 [rM_0_3_133_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_133_21_0) (by decide))
private theorem hP_0_3_133_37 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_133.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_133 [rM_0_3_133_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_133_37_0) (by decide))
private theorem hP_0_3_133_53 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_133.values cT_0_1_53.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_133_53
private theorem hP_0_3_133_69 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_133.values cT_0_1_69.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_133_69
private theorem hP_0_3_133_85 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_133.values cT_0_1_85.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_133_85
private theorem hP_0_3_133_101 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_133.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_133_101
private theorem hP_0_3_133_117 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_133.values cT_0_1_117.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_133_117
private theorem hP_0_3_133_133 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_133.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_133_133
private theorem hP_0_3_133_165 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_133.values cT_0_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_165 [rM_0_3_133_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_133_165_0) (by decide))
private theorem hP_0_3_133_213 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_133.values cT_0_1_213.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_133_213
private theorem hP_0_3_149_5 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_149.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_149_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_149_5_0) (by decide))
private theorem hP_0_3_149_21 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_149.values cT_0_1_21.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_21 [rM_0_3_149_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_149_21_0) (by decide))
private theorem hP_0_3_149_37 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_149.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_149 [rM_0_3_149_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_149_37_0) (by decide))
private theorem hP_0_3_149_53 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_149.values cT_0_1_53.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_149_53
private theorem hP_0_3_149_69 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_149.values cT_0_1_69.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_149_69
private theorem hP_0_3_149_85 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_149.values cT_0_1_85.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_149_85
private theorem hP_0_3_149_101 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_149.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_149_101
private theorem hP_0_3_149_117 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_149.values cT_0_1_117.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_149_117
private theorem hP_0_3_149_133 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_149.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_149_133
private theorem hP_0_3_149_165 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_149.values cT_0_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_165 [rM_0_3_149_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_149_165_0) (by decide))
private theorem hP_0_3_149_213 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_149.values cT_0_1_213.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_149_213
private theorem hP_0_3_165_37 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_165.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_165 [rM_0_3_165_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_165_37_0) (by decide))
private theorem hP_0_3_165_53 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_165.values cT_0_1_53.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_165 [rM_0_3_165_53_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_165_53_0) (by decide))
private theorem hP_0_3_165_101 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_165.values cT_0_1_101.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_165 [rM_0_3_165_101_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_165_101_0) (by decide))
private theorem hP_0_3_165_133 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_165.values cT_0_1_133.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_165 [rM_0_3_165_133_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_165_133_0) (by decide))
private theorem hP_0_3_181_5 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_181.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_181_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_181_5_0) (by decide))
private theorem hP_0_3_181_21 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_181.values cT_0_1_21.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_21 [rM_0_3_181_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_181_21_0) (by decide))
private theorem hP_0_3_181_37 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_181.values cT_0_1_37.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_181_37
private theorem hP_0_3_181_53 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_181.values cT_0_1_53.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_181_53
private theorem hP_0_3_181_69 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_181.values cT_0_1_69.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_181_69
private theorem hP_0_3_181_85 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_181.values cT_0_1_85.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_181_85
private theorem hP_0_3_181_101 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_181.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_181_101
private theorem hP_0_3_181_117 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_181.values cT_0_1_117.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_181_117
private theorem hP_0_3_181_133 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_181.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_181_133
private theorem hP_0_3_181_165 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_181.values cT_0_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_165 [rM_0_3_181_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_181_165_0) (by decide))
private theorem hP_0_3_181_213 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_181.values cT_0_1_213.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_181_213
private theorem hP_0_3_197_5 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_197.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_197_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_197_5_0) (by decide))
private theorem hP_0_3_197_21 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_197.values cT_0_1_21.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_21 [rM_0_3_197_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_197_21_0) (by decide))
private theorem hP_0_3_197_37 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_197.values cT_0_1_37.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_197_37
private theorem hP_0_3_197_53 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_197.values cT_0_1_53.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_197_53
private theorem hP_0_3_197_69 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_197.values cT_0_1_69.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_197_69
private theorem hP_0_3_197_85 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_197.values cT_0_1_85.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_197_85
private theorem hP_0_3_197_101 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_197.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_197_101
private theorem hP_0_3_197_117 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_197.values cT_0_1_117.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_197_117
private theorem hP_0_3_197_133 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_197.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_197_133
private theorem hP_0_3_197_165 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_197.values cT_0_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_165 [rM_0_3_197_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_197_165_0) (by decide))
private theorem hP_0_3_197_213 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_197.values cT_0_1_213.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_197_213
private theorem hP_0_3_213_5 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_213.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_213_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_213_5_0) (by decide))
private theorem hP_0_3_213_37 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_213.values cT_0_1_37.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_213 [rM_0_3_213_37_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_213_37_0) (by decide))
private theorem hP_0_3_213_53 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_213.values cT_0_1_53.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_213 [rM_0_3_213_53_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_213_53_0) (by decide))
private theorem hP_0_3_213_85 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_213.values cT_0_1_85.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_213 [rM_0_3_213_85_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_213_85_0) (by decide))
private theorem hP_0_3_213_101 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_213.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_213_101
private theorem hP_0_3_213_133 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_213.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_213_133
private theorem hP_0_3_229_5 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_229.values cT_0_1_5.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_5 [rM_0_3_229_5_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_229_5_0) (by decide))
private theorem hP_0_3_229_21 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_229.values cT_0_1_21.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_21 [rM_0_3_229_21_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_229_21_0) (by decide))
private theorem hP_0_3_229_37 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_229.values cT_0_1_37.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_229_37
private theorem hP_0_3_229_53 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_229.values cT_0_1_53.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_229_53
private theorem hP_0_3_229_69 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_229.values cT_0_1_69.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_229_69
private theorem hP_0_3_229_85 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_229.values cT_0_1_85.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_229_85
private theorem hP_0_3_229_101 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_229.values cT_0_1_101.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_229_101
private theorem hP_0_3_229_117 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_229.values cT_0_1_117.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_229_117
private theorem hP_0_3_229_133 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_229.values cT_0_1_133.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_229_133
private theorem hP_0_3_229_165 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_229.values cT_0_1_165.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_165 [rM_0_3_229_165_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_229_165_0) (by decide))
private theorem hP_0_3_229_213 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_229.values cT_0_1_213.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_229_213
def sbB_0_3_5 : Nat → List Nat
  | 5 => bT_0_1_5.values
  | 21 => bT_0_1_21.values
  | 37 => bT_0_1_37.values
  | 53 => bT_0_1_53.values
  | 69 => bT_0_1_69.values
  | 85 => bT_0_1_85.values
  | 101 => bT_0_1_101.values
  | 117 => bT_0_1_117.values
  | 133 => bT_0_1_133.values
  | 149 => bT_0_1_149.values
  | 165 => bT_0_1_165.values
  | 181 => bT_0_1_181.values
  | 197 => bT_0_1_197.values
  | 213 => bT_0_1_213.values
  | 229 => bT_0_1_229.values
  | _ => []
def sbC_0_3_5 : Nat → List Nat
  | 5 => cT_0_1_5.values
  | 21 => cT_0_1_21.values
  | 37 => cT_0_1_37.values
  | 53 => cT_0_1_53.values
  | 69 => cT_0_1_69.values
  | 85 => cT_0_1_85.values
  | 101 => cT_0_1_101.values
  | 117 => cT_0_1_117.values
  | 133 => cT_0_1_133.values
  | 165 => cT_0_1_165.values
  | 213 => cT_0_1_213.values
  | _ => []
theorem hSB_0_3_5 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 5) (hc16 : c % 16 = 5) (hA : IsABand 0 3 (a % 240) a) (hb : b ∈ sbB_0_3_5 (b % 240)) (hc : c ∈ sbC_0_3_5 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 3) (B := sbB_0_3_5) (C := sbC_0_3_5) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_3_5
  split
  · unfold sbC_0_3_5
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_5_21
    · exact hP_0_3_5_37
    · exact hP_0_3_5_53
    · exact hP_0_3_5_69
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_5_101
    · exact hP_0_3_5_117
    · exact hP_0_3_5_133
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_5_213
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_21_5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_21_37
    · exact hP_0_3_21_53
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_21_85
    · exact hP_0_3_21_101
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_21_133
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_37_5
    · exact hP_0_3_37_21
    · exact hP_0_3_37_37
    · exact hP_0_3_37_53
    · exact hP_0_3_37_69
    · exact hP_0_3_37_85
    · exact hP_0_3_37_101
    · exact hP_0_3_37_117
    · exact hP_0_3_37_133
    · exact hP_0_3_37_165
    · exact hP_0_3_37_213
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_53_5
    · exact hP_0_3_53_21
    · exact hP_0_3_53_37
    · exact hP_0_3_53_53
    · exact hP_0_3_53_69
    · exact hP_0_3_53_85
    · exact hP_0_3_53_101
    · exact hP_0_3_53_117
    · exact hP_0_3_53_133
    · exact hP_0_3_53_165
    · exact hP_0_3_53_213
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_69_5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_69_37
    · exact hP_0_3_69_53
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_69_85
    · exact hP_0_3_69_101
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_69_133
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_85_21
    · exact hP_0_3_85_37
    · exact hP_0_3_85_53
    · exact hP_0_3_85_69
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_85_101
    · exact hP_0_3_85_117
    · exact hP_0_3_85_133
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_85_213
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_101_5
    · exact hP_0_3_101_21
    · exact hP_0_3_101_37
    · exact hP_0_3_101_53
    · exact hP_0_3_101_69
    · exact hP_0_3_101_85
    · exact hP_0_3_101_101
    · exact hP_0_3_101_117
    · exact hP_0_3_101_133
    · exact hP_0_3_101_165
    · exact hP_0_3_101_213
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_117_5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_117_37
    · exact hP_0_3_117_53
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_117_85
    · exact hP_0_3_117_101
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_117_133
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_133_5
    · exact hP_0_3_133_21
    · exact hP_0_3_133_37
    · exact hP_0_3_133_53
    · exact hP_0_3_133_69
    · exact hP_0_3_133_85
    · exact hP_0_3_133_101
    · exact hP_0_3_133_117
    · exact hP_0_3_133_133
    · exact hP_0_3_133_165
    · exact hP_0_3_133_213
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_149_5
    · exact hP_0_3_149_21
    · exact hP_0_3_149_37
    · exact hP_0_3_149_53
    · exact hP_0_3_149_69
    · exact hP_0_3_149_85
    · exact hP_0_3_149_101
    · exact hP_0_3_149_117
    · exact hP_0_3_149_133
    · exact hP_0_3_149_165
    · exact hP_0_3_149_213
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_165_37
    · exact hP_0_3_165_53
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_165_101
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_165_133
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_181_5
    · exact hP_0_3_181_21
    · exact hP_0_3_181_37
    · exact hP_0_3_181_53
    · exact hP_0_3_181_69
    · exact hP_0_3_181_85
    · exact hP_0_3_181_101
    · exact hP_0_3_181_117
    · exact hP_0_3_181_133
    · exact hP_0_3_181_165
    · exact hP_0_3_181_213
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_197_5
    · exact hP_0_3_197_21
    · exact hP_0_3_197_37
    · exact hP_0_3_197_53
    · exact hP_0_3_197_69
    · exact hP_0_3_197_85
    · exact hP_0_3_197_101
    · exact hP_0_3_197_117
    · exact hP_0_3_197_133
    · exact hP_0_3_197_165
    · exact hP_0_3_197_213
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_213_5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_213_37
    · exact hP_0_3_213_53
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_213_85
    · exact hP_0_3_213_101
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_213_133
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_5
    split
    · exact hP_0_3_229_5
    · exact hP_0_3_229_21
    · exact hP_0_3_229_37
    · exact hP_0_3_229_53
    · exact hP_0_3_229_69
    · exact hP_0_3_229_85
    · exact hP_0_3_229_101
    · exact hP_0_3_229_117
    · exact hP_0_3_229_133
    · exact hP_0_3_229_165
    · exact hP_0_3_229_213
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
