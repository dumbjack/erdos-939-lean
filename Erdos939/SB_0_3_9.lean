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
public import Erdos939.BmBP_57
public import Erdos939.BmBP_58
public import Erdos939.BmBP_60
public import Erdos939.BmBP_62
public import Erdos939.BmBP_64
public import Erdos939.BmBP_68
public import Erdos939.BmBP_71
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
public import Erdos939.Mp_R_101
public import Erdos939.Mp_R_105
public import Erdos939.Mp_R_114
public import Erdos939.Mp_R_122
public import Erdos939.Mp_R_133
public import Erdos939.Mp_R_139
public import Erdos939.Mp_R_145
public import Erdos939.Mp_R_152
public import Erdos939.Mp_R_153
public import Erdos939.Mp_R_160
public import Erdos939.Mp_R_63
public import Erdos939.Mp_R_69
public import Erdos939.Mp_R_71
public import Erdos939.Mp_R_73
public import Erdos939.Mp_R_77

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_3_9_25 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_9.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_9_25
private theorem hP_0_3_9_41 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_9.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_9 [rM_0_3_9_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_9_41_0) (by decide))
private theorem hP_0_3_9_73 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_9.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_9_73
private theorem hP_0_3_9_89 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_9.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_9_89
private theorem hP_0_3_9_137 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_9.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_9_137
private theorem hP_0_3_9_185 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_9.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_9_185
private theorem hP_0_3_25_41 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_25.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_25 [rM_0_3_25_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_25_41_0) (by decide))
private theorem hP_0_3_25_57 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_25.values cT_0_1_57.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_25_57
private theorem hP_0_3_25_73 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_25.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_25_73
private theorem hP_0_3_25_89 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_25.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_25_89
private theorem hP_0_3_25_137 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_25.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_25_137
private theorem hP_0_3_25_153 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_25.values cT_0_1_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_25_153
private theorem hP_0_3_25_201 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_25.values cT_0_1_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_25_201
private theorem hP_0_3_41_25 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_41.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_41_25
private theorem hP_0_3_41_41 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_41.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_0 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_41 [rM_0_3_41_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_41_41_0) (by decide))
private theorem hP_0_3_41_57 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_41.values cT_0_1_57.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_41_57
private theorem hP_0_3_41_73 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_41.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_41_73
private theorem hP_0_3_41_89 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_41.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_41_89
private theorem hP_0_3_41_105 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_41.values cT_0_1_105.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_41_105
private theorem hP_0_3_41_137 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_41.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_41_137
private theorem hP_0_3_41_153 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_41.values cT_0_1_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_41_153
private theorem hP_0_3_41_185 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_41.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_41_185
private theorem hP_0_3_41_201 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_41.values cT_0_1_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_41_201
private theorem hP_0_3_57_25 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_57.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_57_25
private theorem hP_0_3_57_41 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_57.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_57 [rM_0_3_57_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_57_41_0) (by decide))
private theorem hP_0_3_57_73 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_57.values cT_0_1_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_57 [rM_0_3_57_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_57_73_0) (by decide))
private theorem hP_0_3_57_89 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_57.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_57_89
private theorem hP_0_3_57_137 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_57.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_57_137
private theorem hP_0_3_57_185 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_57.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_57_185
private theorem hP_0_3_73_25 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_73.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_73_25
private theorem hP_0_3_73_41 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_73.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_73 [rM_0_3_73_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_73_41_0) (by decide))
private theorem hP_0_3_73_57 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_73.values cT_0_1_57.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_73_57
private theorem hP_0_3_73_73 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_73.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_73_73
private theorem hP_0_3_73_89 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_73.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_73_89
private theorem hP_0_3_73_105 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_73.values cT_0_1_105.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_73_105
private theorem hP_0_3_73_137 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_73.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_73_137
private theorem hP_0_3_73_153 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_73.values cT_0_1_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_73_153
private theorem hP_0_3_73_185 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_73.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_73_185
private theorem hP_0_3_73_201 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_73.values cT_0_1_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_73_201
private theorem hP_0_3_89_25 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_89.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_89_25
private theorem hP_0_3_89_41 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_89.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_192 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_89 [rM_0_3_89_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_89_41_0) (by decide))
private theorem hP_0_3_89_57 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_89.values cT_0_1_57.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_89_57
private theorem hP_0_3_89_73 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_89.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_89_73
private theorem hP_0_3_89_89 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_89.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_89_89
private theorem hP_0_3_89_105 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_89.values cT_0_1_105.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_89_105
private theorem hP_0_3_89_137 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_89.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_89_137
private theorem hP_0_3_89_153 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_89.values cT_0_1_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_89_153
private theorem hP_0_3_89_185 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_89.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_89_185
private theorem hP_0_3_89_201 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_89.values cT_0_1_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_89_201
private theorem hP_0_3_105_41 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_105.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_176 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_105 [rM_0_3_105_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_105_41_0) (by decide))
private theorem hP_0_3_105_73 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_105.values cT_0_1_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_208 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_105 [rM_0_3_105_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_105_73_0) (by decide))
private theorem hP_0_3_105_89 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_105.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_105_89
private theorem hP_0_3_105_137 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_105.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_105_137
private theorem hP_0_3_121_25 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_121.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_121_25
private theorem hP_0_3_121_41 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_121.values cT_0_1_41.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_121_41
private theorem hP_0_3_121_57 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_121.values cT_0_1_57.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_121_57
private theorem hP_0_3_121_73 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_121.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_121_73
private theorem hP_0_3_121_89 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_121.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_121_89
private theorem hP_0_3_121_105 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_121.values cT_0_1_105.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_121_105
private theorem hP_0_3_121_137 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_121.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_121_137
private theorem hP_0_3_121_153 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_121.values cT_0_1_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_121_153
private theorem hP_0_3_121_185 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_121.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_121_185
private theorem hP_0_3_121_201 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_121.values cT_0_1_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_121_201
private theorem hP_0_3_137_25 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_137.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_137_25
private theorem hP_0_3_137_41 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_137.values cT_0_1_41.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_137_41
private theorem hP_0_3_137_57 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_137.values cT_0_1_57.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_137_57
private theorem hP_0_3_137_73 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_137.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_137_73
private theorem hP_0_3_137_89 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_137.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_137_89
private theorem hP_0_3_137_105 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_137.values cT_0_1_105.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_137_105
private theorem hP_0_3_137_137 : NoCoprimeDiff (IsABand 0 3 0) bT_0_1_137.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_0 h) hDir_0_3_137_137
private theorem hP_0_3_137_153 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_137.values cT_0_1_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_137_153
private theorem hP_0_3_137_185 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_137.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_137_185
private theorem hP_0_3_137_201 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_137.values cT_0_1_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_137_201
private theorem hP_0_3_153_25 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_153.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_153_25
private theorem hP_0_3_153_41 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_153.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_128 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_153 [rM_0_3_153_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_153_41_0) (by decide))
private theorem hP_0_3_153_73 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_153.values cT_0_1_73.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_160 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_153 [rM_0_3_153_73_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_153_73_0) (by decide))
private theorem hP_0_3_153_89 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_153.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_153_89
private theorem hP_0_3_153_137 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_153.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_153_137
private theorem hP_0_3_153_185 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_153.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_153_185
private theorem hP_0_3_169_25 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_169.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_169_25
private theorem hP_0_3_169_41 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_169.values cT_0_1_41.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_169_41
private theorem hP_0_3_169_57 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_169.values cT_0_1_57.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_169_57
private theorem hP_0_3_169_73 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_169.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_169_73
private theorem hP_0_3_169_89 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_169.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_169_89
private theorem hP_0_3_169_105 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_169.values cT_0_1_105.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_169_105
private theorem hP_0_3_169_137 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_169.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_169_137
private theorem hP_0_3_169_153 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_169.values cT_0_1_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_169_153
private theorem hP_0_3_169_185 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_169.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_16 h) hDir_0_3_169_185
private theorem hP_0_3_169_201 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_169.values cT_0_1_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_169_201
private theorem hP_0_3_185_41 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_185.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_96 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_185 [rM_0_3_185_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_185_41_0) (by decide))
private theorem hP_0_3_185_57 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_185.values cT_0_1_57.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_185 [rM_0_3_185_57_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_185_57_0) (by decide))
private theorem hP_0_3_185_73 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_185.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_185_73
private theorem hP_0_3_185_89 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_185.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_185_89
private theorem hP_0_3_185_137 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_185.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_185_137
private theorem hP_0_3_185_153 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_185.values cT_0_1_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_185_153
private theorem hP_0_3_185_201 : NoCoprimeDiff (IsABand 0 3 16) bT_0_1_185.values cT_0_1_201.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_185 [rM_0_3_185_201_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_185_201_0) (by decide))
private theorem hP_0_3_201_25 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_201.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_201_25
private theorem hP_0_3_201_41 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_201.values cT_0_1_41.values := noCoprimeDiff_mono (fun _ h => hARev_0_3_80 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_201 [rM_0_3_201_41_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_3_201_41_0) (by decide))
private theorem hP_0_3_201_73 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_201.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_201_73
private theorem hP_0_3_201_89 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_201.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_201_89
private theorem hP_0_3_201_137 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_201.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_201_137
private theorem hP_0_3_201_185 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_201.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_201_185
private theorem hP_0_3_217_25 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_217.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_217_25
private theorem hP_0_3_217_41 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_217.values cT_0_1_41.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_217_41
private theorem hP_0_3_217_57 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_217.values cT_0_1_57.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_217_57
private theorem hP_0_3_217_73 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_217.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_217_73
private theorem hP_0_3_217_89 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_217.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_217_89
private theorem hP_0_3_217_105 : NoCoprimeDiff (IsABand 0 3 128) bT_0_1_217.values cT_0_1_105.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_128 h) hDir_0_3_217_105
private theorem hP_0_3_217_137 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_217.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_217_137
private theorem hP_0_3_217_153 : NoCoprimeDiff (IsABand 0 3 176) bT_0_1_217.values cT_0_1_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_176 h) hDir_0_3_217_153
private theorem hP_0_3_217_185 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_217.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_217_185
private theorem hP_0_3_217_201 : NoCoprimeDiff (IsABand 0 3 224) bT_0_1_217.values cT_0_1_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_224 h) hDir_0_3_217_201
private theorem hP_0_3_233_25 : NoCoprimeDiff (IsABand 0 3 32) bT_0_1_233.values cT_0_1_25.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_32 h) hDir_0_3_233_25
private theorem hP_0_3_233_41 : NoCoprimeDiff (IsABand 0 3 48) bT_0_1_233.values cT_0_1_41.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_48 h) hDir_0_3_233_41
private theorem hP_0_3_233_57 : NoCoprimeDiff (IsABand 0 3 64) bT_0_1_233.values cT_0_1_57.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_64 h) hDir_0_3_233_57
private theorem hP_0_3_233_73 : NoCoprimeDiff (IsABand 0 3 80) bT_0_1_233.values cT_0_1_73.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_80 h) hDir_0_3_233_73
private theorem hP_0_3_233_89 : NoCoprimeDiff (IsABand 0 3 96) bT_0_1_233.values cT_0_1_89.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_96 h) hDir_0_3_233_89
private theorem hP_0_3_233_105 : NoCoprimeDiff (IsABand 0 3 112) bT_0_1_233.values cT_0_1_105.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_112 h) hDir_0_3_233_105
private theorem hP_0_3_233_137 : NoCoprimeDiff (IsABand 0 3 144) bT_0_1_233.values cT_0_1_137.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_144 h) hDir_0_3_233_137
private theorem hP_0_3_233_153 : NoCoprimeDiff (IsABand 0 3 160) bT_0_1_233.values cT_0_1_153.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_160 h) hDir_0_3_233_153
private theorem hP_0_3_233_185 : NoCoprimeDiff (IsABand 0 3 192) bT_0_1_233.values cT_0_1_185.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_192 h) hDir_0_3_233_185
private theorem hP_0_3_233_201 : NoCoprimeDiff (IsABand 0 3 208) bT_0_1_233.values cT_0_1_201.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_3_208 h) hDir_0_3_233_201
def sbB_0_3_9 : Nat → List Nat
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
def sbC_0_3_9 : Nat → List Nat
  | 25 => cT_0_1_25.values
  | 41 => cT_0_1_41.values
  | 57 => cT_0_1_57.values
  | 73 => cT_0_1_73.values
  | 89 => cT_0_1_89.values
  | 105 => cT_0_1_105.values
  | 137 => cT_0_1_137.values
  | 153 => cT_0_1_153.values
  | 185 => cT_0_1_185.values
  | 201 => cT_0_1_201.values
  | _ => []
theorem hSB_0_3_9 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 9) (hc16 : c % 16 = 9) (hA : IsABand 0 3 (a % 240) a) (hb : b ∈ sbB_0_3_9 (b % 240)) (hc : c ∈ sbC_0_3_9 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 3) (B := sbB_0_3_9) (C := sbC_0_3_9) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_3_9
  split
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_9_25
    · exact hP_0_3_9_41
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_9_73
    · exact hP_0_3_9_89
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_9_137
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_9_185
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_25_41
    · exact hP_0_3_25_57
    · exact hP_0_3_25_73
    · exact hP_0_3_25_89
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_25_137
    · exact hP_0_3_25_153
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_25_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_41_25
    · exact hP_0_3_41_41
    · exact hP_0_3_41_57
    · exact hP_0_3_41_73
    · exact hP_0_3_41_89
    · exact hP_0_3_41_105
    · exact hP_0_3_41_137
    · exact hP_0_3_41_153
    · exact hP_0_3_41_185
    · exact hP_0_3_41_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_57_25
    · exact hP_0_3_57_41
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_57_73
    · exact hP_0_3_57_89
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_57_137
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_57_185
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_73_25
    · exact hP_0_3_73_41
    · exact hP_0_3_73_57
    · exact hP_0_3_73_73
    · exact hP_0_3_73_89
    · exact hP_0_3_73_105
    · exact hP_0_3_73_137
    · exact hP_0_3_73_153
    · exact hP_0_3_73_185
    · exact hP_0_3_73_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_89_25
    · exact hP_0_3_89_41
    · exact hP_0_3_89_57
    · exact hP_0_3_89_73
    · exact hP_0_3_89_89
    · exact hP_0_3_89_105
    · exact hP_0_3_89_137
    · exact hP_0_3_89_153
    · exact hP_0_3_89_185
    · exact hP_0_3_89_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_105_41
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_105_73
    · exact hP_0_3_105_89
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_105_137
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_121_25
    · exact hP_0_3_121_41
    · exact hP_0_3_121_57
    · exact hP_0_3_121_73
    · exact hP_0_3_121_89
    · exact hP_0_3_121_105
    · exact hP_0_3_121_137
    · exact hP_0_3_121_153
    · exact hP_0_3_121_185
    · exact hP_0_3_121_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_137_25
    · exact hP_0_3_137_41
    · exact hP_0_3_137_57
    · exact hP_0_3_137_73
    · exact hP_0_3_137_89
    · exact hP_0_3_137_105
    · exact hP_0_3_137_137
    · exact hP_0_3_137_153
    · exact hP_0_3_137_185
    · exact hP_0_3_137_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_153_25
    · exact hP_0_3_153_41
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_153_73
    · exact hP_0_3_153_89
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_153_137
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_153_185
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_169_25
    · exact hP_0_3_169_41
    · exact hP_0_3_169_57
    · exact hP_0_3_169_73
    · exact hP_0_3_169_89
    · exact hP_0_3_169_105
    · exact hP_0_3_169_137
    · exact hP_0_3_169_153
    · exact hP_0_3_169_185
    · exact hP_0_3_169_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_185_41
    · exact hP_0_3_185_57
    · exact hP_0_3_185_73
    · exact hP_0_3_185_89
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_185_137
    · exact hP_0_3_185_153
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact hP_0_3_185_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_201_25
    · exact hP_0_3_201_41
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_201_73
    · exact hP_0_3_201_89
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_201_137
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_3_201_185
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_217_25
    · exact hP_0_3_217_41
    · exact hP_0_3_217_57
    · exact hP_0_3_217_73
    · exact hP_0_3_217_89
    · exact hP_0_3_217_105
    · exact hP_0_3_217_137
    · exact hP_0_3_217_153
    · exact hP_0_3_217_185
    · exact hP_0_3_217_201
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_3_9
    split
    · exact hP_0_3_233_25
    · exact hP_0_3_233_41
    · exact hP_0_3_233_57
    · exact hP_0_3_233_73
    · exact hP_0_3_233_89
    · exact hP_0_3_233_105
    · exact hP_0_3_233_137
    · exact hP_0_3_233_153
    · exact hP_0_3_233_185
    · exact hP_0_3_233_201
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
