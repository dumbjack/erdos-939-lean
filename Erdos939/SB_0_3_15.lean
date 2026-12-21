module
public import Erdos939.ADefs
public import Erdos939.AWrap_0_3
public import Erdos939.BT_0_1_0
public import Erdos939.BT_0_1_1
public import Erdos939.BT_0_1_2
public import Erdos939.BT_0_1_3
public import Erdos939.BT_0_1_4
public import Erdos939.BT_0_1_5
public import Erdos939.BmBP_55
public import Erdos939.BmBP_57
public import Erdos939.BmBP_59
public import Erdos939.BmBP_61
public import Erdos939.BmBP_63
public import Erdos939.BmBP_64
public import Erdos939.BmBP_66
public import Erdos939.BmBP_67
public import Erdos939.BmBP_69
public import Erdos939.BmBP_70
public import Erdos939.BmBP_72
public import Erdos939.BmBP_73
public import Erdos939.BmB_0_1_15
public import Erdos939.BmCP_17
public import Erdos939.BmCP_19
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
public import Erdos939.Mp_F_108
public import Erdos939.Mp_F_117
public import Erdos939.Mp_F_134
public import Erdos939.Mp_F_148
public import Erdos939.Mp_F_157
public import Erdos939.Mp_F_67
public import Erdos939.Mp_F_76
public import Erdos939.Mp_F_89
public import Erdos939.Mp_F_97
public import Erdos939.Mp_R_101
public import Erdos939.Mp_R_105
public import Erdos939.Mp_R_111
public import Erdos939.Mp_R_113
public import Erdos939.Mp_R_122
public import Erdos939.Mp_R_123
public import Erdos939.Mp_R_124
public import Erdos939.Mp_R_127
public import Erdos939.Mp_R_128
public import Erdos939.Mp_R_132
public import Erdos939.Mp_R_138
public import Erdos939.Mp_R_139
public import Erdos939.Mp_R_141
public import Erdos939.Mp_R_145
public import Erdos939.Mp_R_151
public import Erdos939.Mp_R_153
public import Erdos939.Mp_R_155
public import Erdos939.Mp_R_160
public import Erdos939.Mp_R_161
public import Erdos939.Mp_R_162
public import Erdos939.Mp_R_63
public import Erdos939.Mp_R_69
public import Erdos939.Mp_R_70
public import Erdos939.Mp_R_72
public import Erdos939.Mp_R_78
public import Erdos939.Mp_R_79
public import Erdos939.Mp_R_81
public import Erdos939.Mp_R_87
public import Erdos939.Mp_R_91
public import Erdos939.Mp_R_92
public import Erdos939.Mp_R_93
public import Erdos939.Mp_R_95
public import Erdos939.Mp_R_99

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_3_15_31 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_15.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_15 [rM_0_3_15_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_15_31_0) (by decide))
private theorem hP_0_3_15_47 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_15.values cT_0_1_47.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_15 [rM_0_3_15_47_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_15_47_0) (by decide))
private theorem hP_0_3_15_79 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_15.values cT_0_1_79.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_15 [rM_0_3_15_79_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_15_79_0) (by decide))
private theorem hP_0_3_31_15 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_31.values cT_0_1_15.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_15 [rM_0_3_31_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_31_15_0) (by decide))
private theorem hP_0_3_31_31 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_31.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_31 [rM_0_3_31_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_31_31_0) (by decide))
private theorem hP_0_3_31_47 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_31.values cT_0_1_47.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_31 [rM_0_3_31_47_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_31_47_0) (by decide))
private theorem hP_0_3_31_63 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_31.values cT_0_1_63.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_31 [rM_0_3_31_63_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_31_63_0) (by decide))
private theorem hP_0_3_31_79 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_31.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_31_79
private theorem hP_0_3_31_95 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_31.values cT_0_1_95.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_31_95
private theorem hP_0_3_31_111 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_31.values cT_0_1_111.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_31 [rM_0_3_31_111_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_31_111_0) (by decide))
private theorem hP_0_3_31_159 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_31.values cT_0_1_159.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_31_159
private theorem hP_0_3_31_175 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_31.values cT_0_1_175.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_31 [rM_0_3_31_175_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_31_175_0) (by decide))
private theorem hP_0_3_31_207 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_31.values cT_0_1_207.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_31_207
private theorem hP_0_3_47_15 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_47.values cT_0_1_15.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_15 [rM_0_3_47_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_47_15_0) (by decide))
private theorem hP_0_3_47_31 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_47.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_47 [rM_0_3_47_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_47_31_0) (by decide))
private theorem hP_0_3_47_47 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_47.values cT_0_1_47.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_47 [rM_0_3_47_47_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_47_47_0) (by decide))
private theorem hP_0_3_47_63 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_47.values cT_0_1_63.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_47 [rM_0_3_47_63_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_47_63_0) (by decide))
private theorem hP_0_3_47_79 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_47.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_47_79
private theorem hP_0_3_47_95 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_47.values cT_0_1_95.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_47_95
private theorem hP_0_3_47_111 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_47.values cT_0_1_111.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_47 [rM_0_3_47_111_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_47_111_0) (by decide))
private theorem hP_0_3_47_159 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_47.values cT_0_1_159.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_47_159
private theorem hP_0_3_47_175 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_47.values cT_0_1_175.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_47_175
private theorem hP_0_3_47_207 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_47.values cT_0_1_207.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_47_207
private theorem hP_0_3_63_31 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_63.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_63 [rM_0_3_63_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_63_31_0) (by decide))
private theorem hP_0_3_63_47 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_63.values cT_0_1_47.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_63 [rM_0_3_63_47_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_63_47_0) (by decide))
private theorem hP_0_3_63_79 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_63.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_63_79
private theorem hP_0_3_63_95 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_63.values cT_0_1_95.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_63 [rM_0_3_63_95_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_63_95_0) (by decide))
private theorem hP_0_3_63_175 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_63.values cT_0_1_175.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_63 [rM_0_3_63_175_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_63_175_0) (by decide))
private theorem hP_0_3_79_15 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_79.values cT_0_1_15.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_15 [rM_0_3_79_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_79_15_0) (by decide))
private theorem hP_0_3_79_31 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_79.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_79 [rM_0_3_79_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_79_31_0) (by decide))
private theorem hP_0_3_79_47 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_79.values cT_0_1_47.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_79_47
private theorem hP_0_3_79_63 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_79.values cT_0_1_63.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_79_63
private theorem hP_0_3_79_79 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_79.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_79_79
private theorem hP_0_3_79_95 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_79.values cT_0_1_95.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_79_95
private theorem hP_0_3_79_111 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_79.values cT_0_1_111.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_79_111
private theorem hP_0_3_79_159 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_79.values cT_0_1_159.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_79_159
private theorem hP_0_3_79_175 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_79.values cT_0_1_175.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_79_175
private theorem hP_0_3_79_207 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_79.values cT_0_1_207.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_79_207
private theorem hP_0_3_95_31 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_95.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_95 [rM_0_3_95_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_95_31_0) (by decide))
private theorem hP_0_3_95_47 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_95.values cT_0_1_47.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_95 [rM_0_3_95_47_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_95_47_0) (by decide))
private theorem hP_0_3_95_63 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_95.values cT_0_1_63.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_95 [rM_0_3_95_63_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_95_63_0) (by decide))
private theorem hP_0_3_95_79 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_95.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_95_79
private theorem hP_0_3_95_111 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_95.values cT_0_1_111.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_95 [rM_0_3_95_111_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_95_111_0) (by decide))
private theorem hP_0_3_95_159 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_95.values cT_0_1_159.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_95_159
private theorem hP_0_3_95_207 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_95.values cT_0_1_207.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_95_207
private theorem hP_0_3_111_31 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_111.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_111 [rM_0_3_111_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_111_31_0) (by decide))
private theorem hP_0_3_111_47 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_111.values cT_0_1_47.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_111 [rM_0_3_111_47_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_111_47_0) (by decide))
private theorem hP_0_3_111_79 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_111.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_111_79
private theorem hP_0_3_111_95 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_111.values cT_0_1_95.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_111 [rM_0_3_111_95_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_111_95_0) (by decide))
private theorem hP_0_3_111_175 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_111.values cT_0_1_175.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_111 [rM_0_3_111_175_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_111_175_0) (by decide))
private theorem hP_0_3_127_15 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_127.values cT_0_1_15.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_15 [rM_0_3_127_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_127_15_0) (by decide))
private theorem hP_0_3_127_31 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_127.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_144 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_127 [rM_0_3_127_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_127_31_0) (by decide))
private theorem hP_0_3_127_47 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_127.values cT_0_1_47.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_127 [rM_0_3_127_47_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_127_47_0) (by decide))
private theorem hP_0_3_127_63 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_127.values cT_0_1_63.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_127 [rM_0_3_127_63_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_127_63_0) (by decide))
private theorem hP_0_3_127_79 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_127.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_127_79
private theorem hP_0_3_127_95 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_127.values cT_0_1_95.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_127_95
private theorem hP_0_3_127_111 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_127.values cT_0_1_111.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_127 [rM_0_3_127_111_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_127_111_0) (by decide))
private theorem hP_0_3_127_159 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_127.values cT_0_1_159.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_127_159
private theorem hP_0_3_127_175 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_127.values cT_0_1_175.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_127_175
private theorem hP_0_3_127_207 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_127.values cT_0_1_207.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_127_207
private theorem hP_0_3_143_15 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_143.values cT_0_1_15.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_15 [rM_0_3_143_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_143_15_0) (by decide))
private theorem hP_0_3_143_31 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_143.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_143 [rM_0_3_143_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_143_31_0) (by decide))
private theorem hP_0_3_143_47 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_143.values cT_0_1_47.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_143_47
private theorem hP_0_3_143_63 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_143.values cT_0_1_63.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_143_63
private theorem hP_0_3_143_79 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_143.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_143_79
private theorem hP_0_3_143_95 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_143.values cT_0_1_95.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_143_95
private theorem hP_0_3_143_111 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_143.values cT_0_1_111.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_143_111
private theorem hP_0_3_143_159 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_143.values cT_0_1_159.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_143_159
private theorem hP_0_3_143_175 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_143.values cT_0_1_175.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_143_175
private theorem hP_0_3_143_207 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_143.values cT_0_1_207.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_143_207
private theorem hP_0_3_159_31 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_159.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_159 [rM_0_3_159_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_159_31_0) (by decide))
private theorem hP_0_3_159_47 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_159.values cT_0_1_47.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_159 [rM_0_3_159_47_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_159_47_0) (by decide))
private theorem hP_0_3_159_79 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_159.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_159_79
private theorem hP_0_3_159_95 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_159.values cT_0_1_95.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_159_95
private theorem hP_0_3_159_175 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_159.values cT_0_1_175.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_159_175
private theorem hP_0_3_175_31 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_175.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_175 [rM_0_3_175_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_175_31_0) (by decide))
private theorem hP_0_3_175_47 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_175.values cT_0_1_47.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_175 [rM_0_3_175_47_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_175_47_0) (by decide))
private theorem hP_0_3_175_63 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_175.values cT_0_1_63.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_175 [rM_0_3_175_63_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_175_63_0) (by decide))
private theorem hP_0_3_175_79 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_175.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_175_79
private theorem hP_0_3_175_111 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_175.values cT_0_1_111.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_175 [rM_0_3_175_111_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_175_111_0) (by decide))
private theorem hP_0_3_175_159 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_175.values cT_0_1_159.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_175_159
private theorem hP_0_3_175_207 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_175.values cT_0_1_207.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_175 [rM_0_3_175_207_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_175_207_0) (by decide))
private theorem hP_0_3_191_15 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_191.values cT_0_1_15.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_15 [rM_0_3_191_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_191_15_0) (by decide))
private theorem hP_0_3_191_31 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_191.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_31 [rM_0_3_191_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_191_31_0) (by decide))
private theorem hP_0_3_191_47 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_191.values cT_0_1_47.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_191_47
private theorem hP_0_3_191_63 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_191.values cT_0_1_63.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_191_63
private theorem hP_0_3_191_79 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_191.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_191_79
private theorem hP_0_3_191_95 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_191.values cT_0_1_95.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_191_95
private theorem hP_0_3_191_111 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_191.values cT_0_1_111.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_191_111
private theorem hP_0_3_191_159 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_191.values cT_0_1_159.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_191_159
private theorem hP_0_3_191_175 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_191.values cT_0_1_175.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_191_175
private theorem hP_0_3_191_207 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_191.values cT_0_1_207.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_191_207
private theorem hP_0_3_207_31 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_207.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_207 [rM_0_3_207_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_207_31_0) (by decide))
private theorem hP_0_3_207_47 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_207.values cT_0_1_47.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_207 [rM_0_3_207_47_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_207_47_0) (by decide))
private theorem hP_0_3_207_79 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_207.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_207_79
private theorem hP_0_3_207_95 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_207.values cT_0_1_95.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_207 [rM_0_3_207_95_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_207_95_0) (by decide))
private theorem hP_0_3_207_175 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_207.values cT_0_1_175.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_207 [rM_0_3_207_175_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_207_175_0) (by decide))
private theorem hP_0_3_223_15 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_223.values cT_0_1_15.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_15 [rM_0_3_223_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_223_15_0) (by decide))
private theorem hP_0_3_223_31 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_223.values cT_0_1_31.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_48 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_223 [rM_0_3_223_31_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_223_31_0) (by decide))
private theorem hP_0_3_223_47 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_223.values cT_0_1_47.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_223_47
private theorem hP_0_3_223_63 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_223.values cT_0_1_63.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_223 [rM_0_3_223_63_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_223_63_0) (by decide))
private theorem hP_0_3_223_79 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_223.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_223_79
private theorem hP_0_3_223_95 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_223.values cT_0_1_95.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_223_95
private theorem hP_0_3_223_111 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_223.values cT_0_1_111.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_223_111
private theorem hP_0_3_223_159 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_223.values cT_0_1_159.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_223_159
private theorem hP_0_3_223_175 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_223.values cT_0_1_175.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_223_175
private theorem hP_0_3_223_207 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_223.values cT_0_1_207.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_223_207
private theorem hP_0_3_239_15 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_239.values cT_0_1_15.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_3_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_1_15 [rM_0_3_239_15_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_239_15_0) (by decide))
private theorem hP_0_3_239_31 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_239.values cT_0_1_31.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_239_31
private theorem hP_0_3_239_47 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_239.values cT_0_1_47.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_239_47
private theorem hP_0_3_239_63 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_239.values cT_0_1_63.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_239_63
private theorem hP_0_3_239_79 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_239.values cT_0_1_79.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_239_79
private theorem hP_0_3_239_95 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_239.values cT_0_1_95.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_239_95
private theorem hP_0_3_239_111 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_239.values cT_0_1_111.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_239_111
private theorem hP_0_3_239_159 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_239.values cT_0_1_159.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_239_159
private theorem hP_0_3_239_175 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_239.values cT_0_1_175.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_239_175
private theorem hP_0_3_239_207 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_239.values cT_0_1_207.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_239_207
def sbB_0_3_15 : Nat → List Nat
  | 15 => bT_0_1_15.values
  | 31 => bT_0_1_31.values
  | 47 => bT_0_1_47.values
  | 63 => bT_0_1_63.values
  | 79 => bT_0_1_79.values
  | 95 => bT_0_1_95.values
  | 111 => bT_0_1_111.values
  | 127 => bT_0_1_127.values
  | 143 => bT_0_1_143.values
  | 159 => bT_0_1_159.values
  | 175 => bT_0_1_175.values
  | 191 => bT_0_1_191.values
  | 207 => bT_0_1_207.values
  | 223 => bT_0_1_223.values
  | 239 => bT_0_1_239.values
  | _ => []
def sbC_0_3_15 : Nat → List Nat
  | 15 => cT_0_1_15.values
  | 31 => cT_0_1_31.values
  | 47 => cT_0_1_47.values
  | 63 => cT_0_1_63.values
  | 79 => cT_0_1_79.values
  | 95 => cT_0_1_95.values
  | 111 => cT_0_1_111.values
  | 159 => cT_0_1_159.values
  | 175 => cT_0_1_175.values
  | 207 => cT_0_1_207.values
  | _ => []
theorem hSB_0_3_15 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 15) (hc16 : c % 16 = 15) (hA : IsABand 0 3 (a % 240) a) (hb : b ∈ sbB_0_3_15 (b % 240)) (hc : c ∈ sbC_0_3_15 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 3) (B := sbB_0_3_15) (C := sbC_0_3_15) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_3_15
  split
  · unfold sbC_0_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_15_31
    · exact hP_0_3_15_47
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_15_79
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact hP_0_3_31_15
    · exact hP_0_3_31_31
    · exact hP_0_3_31_47
    · exact hP_0_3_31_63
    · exact hP_0_3_31_79
    · exact hP_0_3_31_95
    · exact hP_0_3_31_111
    · exact hP_0_3_31_159
    · exact hP_0_3_31_175
    · exact hP_0_3_31_207
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact hP_0_3_47_15
    · exact hP_0_3_47_31
    · exact hP_0_3_47_47
    · exact hP_0_3_47_63
    · exact hP_0_3_47_79
    · exact hP_0_3_47_95
    · exact hP_0_3_47_111
    · exact hP_0_3_47_159
    · exact hP_0_3_47_175
    · exact hP_0_3_47_207
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_63_31
    · exact hP_0_3_63_47
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_63_79
    · exact hP_0_3_63_95
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_63_175
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact hP_0_3_79_15
    · exact hP_0_3_79_31
    · exact hP_0_3_79_47
    · exact hP_0_3_79_63
    · exact hP_0_3_79_79
    · exact hP_0_3_79_95
    · exact hP_0_3_79_111
    · exact hP_0_3_79_159
    · exact hP_0_3_79_175
    · exact hP_0_3_79_207
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_95_31
    · exact hP_0_3_95_47
    · exact hP_0_3_95_63
    · exact hP_0_3_95_79
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_95_111
    · exact hP_0_3_95_159
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_95_207
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_111_31
    · exact hP_0_3_111_47
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_111_79
    · exact hP_0_3_111_95
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_111_175
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact hP_0_3_127_15
    · exact hP_0_3_127_31
    · exact hP_0_3_127_47
    · exact hP_0_3_127_63
    · exact hP_0_3_127_79
    · exact hP_0_3_127_95
    · exact hP_0_3_127_111
    · exact hP_0_3_127_159
    · exact hP_0_3_127_175
    · exact hP_0_3_127_207
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact hP_0_3_143_15
    · exact hP_0_3_143_31
    · exact hP_0_3_143_47
    · exact hP_0_3_143_63
    · exact hP_0_3_143_79
    · exact hP_0_3_143_95
    · exact hP_0_3_143_111
    · exact hP_0_3_143_159
    · exact hP_0_3_143_175
    · exact hP_0_3_143_207
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_159_31
    · exact hP_0_3_159_47
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_159_79
    · exact hP_0_3_159_95
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_159_175
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_175_31
    · exact hP_0_3_175_47
    · exact hP_0_3_175_63
    · exact hP_0_3_175_79
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_175_111
    · exact hP_0_3_175_159
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_175_207
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact hP_0_3_191_15
    · exact hP_0_3_191_31
    · exact hP_0_3_191_47
    · exact hP_0_3_191_63
    · exact hP_0_3_191_79
    · exact hP_0_3_191_95
    · exact hP_0_3_191_111
    · exact hP_0_3_191_159
    · exact hP_0_3_191_175
    · exact hP_0_3_191_207
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_207_31
    · exact hP_0_3_207_47
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_207_79
    · exact hP_0_3_207_95
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_207_175
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact hP_0_3_223_15
    · exact hP_0_3_223_31
    · exact hP_0_3_223_47
    · exact hP_0_3_223_63
    · exact hP_0_3_223_79
    · exact hP_0_3_223_95
    · exact hP_0_3_223_111
    · exact hP_0_3_223_159
    · exact hP_0_3_223_175
    · exact hP_0_3_223_207
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_15
    split
    · exact hP_0_3_239_15
    · exact hP_0_3_239_31
    · exact hP_0_3_239_47
    · exact hP_0_3_239_63
    · exact hP_0_3_239_79
    · exact hP_0_3_239_95
    · exact hP_0_3_239_111
    · exact hP_0_3_239_159
    · exact hP_0_3_239_175
    · exact hP_0_3_239_207
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
