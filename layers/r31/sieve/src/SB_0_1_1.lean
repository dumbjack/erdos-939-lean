import ADefs
import AWrap_0_2
import BT_0_1_0
import BT_0_1_1
import BT_0_1_2
import BT_0_1_3
import BT_0_1_4
import BT_0_1_5
import BmBP_54
import BmBP_56
import BmBP_59
import BmBP_63
import BmBP_65
import BmBP_67
import BmBP_70
import BmBP_73
import BmCP_15
import BmCP_16
import BmC_0_0_1
import BmC_0_0_145
import BmC_0_0_81
import CT_0_0_0
import CT_0_0_1
import Dir_1
import Dir_2
import Dir_3
import Mp_F_17
import Mp_F_18
import Mp_F_19
import Mp_F_22
import Mp_F_23
import Mp_F_27
import Mp_F_29
import Mp_F_30
import Mp_F_33
import Mp_F_35
import Mp_F_37
import Mp_F_38
import Mp_F_41
import Mp_F_42
import Mp_F_45
import Mp_F_47
import Mp_F_49
import Mp_F_50
import Mp_F_53
import Mp_F_55
import Mp_F_56
import Mp_F_58
import Mp_F_59
import Mp_R_20
import Mp_R_24
import Mp_R_31
import Mp_R_39
import Mp_R_60
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_0_1_1_1 : NoCoprimeDiff (IsABand 0 2 0) bT_0_1_1.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_0 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_1_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_1_1_0) (by decide))
private theorem hP_0_1_1_49 : NoCoprimeDiff (IsABand 0 2 48) bT_0_1_1.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_1_1_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_1_49_0) (by decide))
private theorem hP_0_1_1_81 : NoCoprimeDiff (IsABand 0 2 80) bT_0_1_1.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_1_1_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_1_81_0) (by decide))
private theorem hP_0_1_1_129 : NoCoprimeDiff (IsABand 0 2 128) bT_0_1_1.values cT_0_0_129.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_128 h) hDir_0_1_1_129
private theorem hP_0_1_1_145 : NoCoprimeDiff (IsABand 0 2 144) bT_0_1_1.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_1_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_1_145_0) (by decide))
private theorem hP_0_1_1_225 : NoCoprimeDiff (IsABand 0 2 224) bT_0_1_1.values cT_0_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_225 [rM_0_1_1_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_1_225_0) (by decide))
private theorem hP_0_1_17_1 : NoCoprimeDiff (IsABand 0 2 224) bT_0_1_17.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_17_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_17_1_0) (by decide))
private theorem hP_0_1_17_49 : NoCoprimeDiff (IsABand 0 2 32) bT_0_1_17.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_17 [rM_0_1_17_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_17_49_0) (by decide))
private theorem hP_0_1_17_81 : NoCoprimeDiff (IsABand 0 2 64) bT_0_1_17.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_1_17_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_17_81_0) (by decide))
private theorem hP_0_1_17_129 : NoCoprimeDiff (IsABand 0 2 112) bT_0_1_17.values cT_0_0_129.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_17 [rM_0_1_17_129_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_17_129_0) (by decide))
private theorem hP_0_1_17_145 : NoCoprimeDiff (IsABand 0 2 128) bT_0_1_17.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_17_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_17_145_0) (by decide))
private theorem hP_0_1_17_225 : NoCoprimeDiff (IsABand 0 2 208) bT_0_1_17.values cT_0_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_225 [rM_0_1_17_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_17_225_0) (by decide))
private theorem hP_0_1_33_1 : NoCoprimeDiff (IsABand 0 2 208) bT_0_1_33.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_33_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_33_1_0) (by decide))
private theorem hP_0_1_33_49 : NoCoprimeDiff (IsABand 0 2 16) bT_0_1_33.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_33 [rM_0_1_33_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_33_49_0) (by decide))
private theorem hP_0_1_33_145 : NoCoprimeDiff (IsABand 0 2 112) bT_0_1_33.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_33_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_33_145_0) (by decide))
private theorem hP_0_1_49_1 : NoCoprimeDiff (IsABand 0 2 192) bT_0_1_49.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_49_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_49_1_0) (by decide))
private theorem hP_0_1_49_49 : NoCoprimeDiff (IsABand 0 2 0) bT_0_1_49.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_0 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_1_49_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_49_49_0) (by decide))
private theorem hP_0_1_49_81 : NoCoprimeDiff (IsABand 0 2 32) bT_0_1_49.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_1_49_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_49_81_0) (by decide))
private theorem hP_0_1_49_129 : NoCoprimeDiff (IsABand 0 2 80) bT_0_1_49.values cT_0_0_129.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_80 h) hDir_0_1_49_129
private theorem hP_0_1_49_145 : NoCoprimeDiff (IsABand 0 2 96) bT_0_1_49.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_49_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_49_145_0) (by decide))
private theorem hP_0_1_49_225 : NoCoprimeDiff (IsABand 0 2 176) bT_0_1_49.values cT_0_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_225 [rM_0_1_49_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_49_225_0) (by decide))
private theorem hP_0_1_65_1 : NoCoprimeDiff (IsABand 0 2 176) bT_0_1_65.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_65_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_65_1_0) (by decide))
private theorem hP_0_1_65_49 : NoCoprimeDiff (IsABand 0 2 224) bT_0_1_65.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_65 [rM_0_1_65_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_65_49_0) (by decide))
private theorem hP_0_1_65_81 : NoCoprimeDiff (IsABand 0 2 16) bT_0_1_65.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_1_65_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_65_81_0) (by decide))
private theorem hP_0_1_65_129 : NoCoprimeDiff (IsABand 0 2 64) bT_0_1_65.values cT_0_0_129.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_65 [rM_0_1_65_129_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_65_129_0) (by decide))
private theorem hP_0_1_81_1 : NoCoprimeDiff (IsABand 0 2 160) bT_0_1_81.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_81_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_81_1_0) (by decide))
private theorem hP_0_1_81_49 : NoCoprimeDiff (IsABand 0 2 208) bT_0_1_81.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_1_81_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_81_49_0) (by decide))
private theorem hP_0_1_81_145 : NoCoprimeDiff (IsABand 0 2 64) bT_0_1_81.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_81_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_81_145_0) (by decide))
private theorem hP_0_1_97_1 : NoCoprimeDiff (IsABand 0 2 144) bT_0_1_97.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_97_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_97_1_0) (by decide))
private theorem hP_0_1_97_49 : NoCoprimeDiff (IsABand 0 2 192) bT_0_1_97.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_1_97_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_97_49_0) (by decide))
private theorem hP_0_1_97_81 : NoCoprimeDiff (IsABand 0 2 224) bT_0_1_97.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_1_97_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_97_81_0) (by decide))
private theorem hP_0_1_97_129 : NoCoprimeDiff (IsABand 0 2 32) bT_0_1_97.values cT_0_0_129.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_32 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_97 [rM_0_1_97_129_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_97_129_0) (by decide))
private theorem hP_0_1_97_145 : NoCoprimeDiff (IsABand 0 2 48) bT_0_1_97.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_97_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_97_145_0) (by decide))
private theorem hP_0_1_97_225 : NoCoprimeDiff (IsABand 0 2 128) bT_0_1_97.values cT_0_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_225 [rM_0_1_97_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_97_225_0) (by decide))
private theorem hP_0_1_113_1 : NoCoprimeDiff (IsABand 0 2 128) bT_0_1_113.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_113_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_113_1_0) (by decide))
private theorem hP_0_1_113_49 : NoCoprimeDiff (IsABand 0 2 176) bT_0_1_113.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_1_113_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_113_49_0) (by decide))
private theorem hP_0_1_113_81 : NoCoprimeDiff (IsABand 0 2 208) bT_0_1_113.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_1_113_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_113_81_0) (by decide))
private theorem hP_0_1_113_129 : NoCoprimeDiff (IsABand 0 2 16) bT_0_1_113.values cT_0_0_129.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_16 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_113 [rM_0_1_113_129_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_113_129_0) (by decide))
private theorem hP_0_1_113_145 : NoCoprimeDiff (IsABand 0 2 32) bT_0_1_113.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_113_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_113_145_0) (by decide))
private theorem hP_0_1_113_225 : NoCoprimeDiff (IsABand 0 2 112) bT_0_1_113.values cT_0_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_225 [rM_0_1_113_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_113_225_0) (by decide))
private theorem hP_0_1_129_1 : NoCoprimeDiff (IsABand 0 2 112) bT_0_1_129.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_129_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_129_1_0) (by decide))
private theorem hP_0_1_129_49 : NoCoprimeDiff (IsABand 0 2 160) bT_0_1_129.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_1_129_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_129_49_0) (by decide))
private theorem hP_0_1_129_145 : NoCoprimeDiff (IsABand 0 2 16) bT_0_1_129.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_129_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_129_145_0) (by decide))
private theorem hP_0_1_145_1 : NoCoprimeDiff (IsABand 0 2 96) bT_0_1_145.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_145_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_145_1_0) (by decide))
private theorem hP_0_1_145_49 : NoCoprimeDiff (IsABand 0 2 144) bT_0_1_145.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_1_145_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_145_49_0) (by decide))
private theorem hP_0_1_145_81 : NoCoprimeDiff (IsABand 0 2 176) bT_0_1_145.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_1_145_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_145_81_0) (by decide))
private theorem hP_0_1_145_129 : NoCoprimeDiff (IsABand 0 2 224) bT_0_1_145.values cT_0_0_129.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_224 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_145 [rM_0_1_145_129_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_145_129_0) (by decide))
private theorem hP_0_1_161_1 : NoCoprimeDiff (IsABand 0 2 80) bT_0_1_161.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_161_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_161_1_0) (by decide))
private theorem hP_0_1_161_49 : NoCoprimeDiff (IsABand 0 2 128) bT_0_1_161.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_1_161_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_161_49_0) (by decide))
private theorem hP_0_1_161_81 : NoCoprimeDiff (IsABand 0 2 160) bT_0_1_161.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_1_161_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_161_81_0) (by decide))
private theorem hP_0_1_161_129 : NoCoprimeDiff (IsABand 0 2 208) bT_0_1_161.values cT_0_0_129.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_208 h) hDir_0_1_161_129
private theorem hP_0_1_161_145 : NoCoprimeDiff (IsABand 0 2 224) bT_0_1_161.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_161_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_161_145_0) (by decide))
private theorem hP_0_1_161_225 : NoCoprimeDiff (IsABand 0 2 64) bT_0_1_161.values cT_0_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_225 [rM_0_1_161_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_161_225_0) (by decide))
private theorem hP_0_1_177_1 : NoCoprimeDiff (IsABand 0 2 64) bT_0_1_177.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_177_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_177_1_0) (by decide))
private theorem hP_0_1_177_49 : NoCoprimeDiff (IsABand 0 2 112) bT_0_1_177.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_112 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_177 [rM_0_1_177_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_177_49_0) (by decide))
private theorem hP_0_1_177_145 : NoCoprimeDiff (IsABand 0 2 208) bT_0_1_177.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_177_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_177_145_0) (by decide))
private theorem hP_0_1_193_1 : NoCoprimeDiff (IsABand 0 2 48) bT_0_1_193.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_193_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_193_1_0) (by decide))
private theorem hP_0_1_193_49 : NoCoprimeDiff (IsABand 0 2 96) bT_0_1_193.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_1_193_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_193_49_0) (by decide))
private theorem hP_0_1_193_81 : NoCoprimeDiff (IsABand 0 2 128) bT_0_1_193.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_1_193_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_193_81_0) (by decide))
private theorem hP_0_1_193_129 : NoCoprimeDiff (IsABand 0 2 176) bT_0_1_193.values cT_0_0_129.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_176 h) hDir_0_1_193_129
private theorem hP_0_1_193_145 : NoCoprimeDiff (IsABand 0 2 192) bT_0_1_193.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_193_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_193_145_0) (by decide))
private theorem hP_0_1_193_225 : NoCoprimeDiff (IsABand 0 2 32) bT_0_1_193.values cT_0_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_225 [rM_0_1_193_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_193_225_0) (by decide))
private theorem hP_0_1_209_1 : NoCoprimeDiff (IsABand 0 2 32) bT_0_1_209.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_209_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_209_1_0) (by decide))
private theorem hP_0_1_209_49 : NoCoprimeDiff (IsABand 0 2 80) bT_0_1_209.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_49 [rM_0_1_209_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_209_49_0) (by decide))
private theorem hP_0_1_209_81 : NoCoprimeDiff (IsABand 0 2 112) bT_0_1_209.values cT_0_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_81 [rM_0_1_209_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_209_81_0) (by decide))
private theorem hP_0_1_209_129 : NoCoprimeDiff (IsABand 0 2 160) bT_0_1_209.values cT_0_0_129.values := noCoprimeDiff_of_diffRows (fun _ h => hAFast_0_2_160 h) hDir_0_1_209_129
private theorem hP_0_1_209_145 : NoCoprimeDiff (IsABand 0 2 176) bT_0_1_209.values cT_0_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_145 [rM_0_1_209_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_209_145_0) (by decide))
private theorem hP_0_1_209_225 : NoCoprimeDiff (IsABand 0 2 16) bT_0_1_209.values cT_0_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_225 [rM_0_1_209_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_209_225_0) (by decide))
private theorem hP_0_1_225_1 : NoCoprimeDiff (IsABand 0 2 16) bT_0_1_225.values cT_0_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_0_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_0_0_1 [rM_0_1_225_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_225_1_0) (by decide))
private theorem hP_0_1_225_49 : NoCoprimeDiff (IsABand 0 2 64) bT_0_1_225.values cT_0_0_49.values := noCoprimeDiff_mono (fun _ h => hARev_0_2_64 h) (noCoprimeDiff_of_rev_chunks (by decide) hbB_0_1_225 [rM_0_1_225_49_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_0_1_225_49_0) (by decide))
def sbB_0_1_1 : Nat → List Nat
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
def sbC_0_1_1 : Nat → List Nat
  | 1 => cT_0_0_1.values
  | 49 => cT_0_0_49.values
  | 81 => cT_0_0_81.values
  | 129 => cT_0_0_129.values
  | 145 => cT_0_0_145.values
  | 225 => cT_0_0_225.values
  | _ => []
theorem hSB_0_1_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 0 2 (a % 240) a) (hb : b ∈ sbB_0_1_1 (b % 240)) (hc : c ∈ sbC_0_1_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 0 2) (B := sbB_0_1_1) (C := sbC_0_1_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_0_1_1
  split
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_1_1
    · exact hP_0_1_1_49
    · exact hP_0_1_1_81
    · exact hP_0_1_1_129
    · exact hP_0_1_1_145
    · exact hP_0_1_1_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_17_1
    · exact hP_0_1_17_49
    · exact hP_0_1_17_81
    · exact hP_0_1_17_129
    · exact hP_0_1_17_145
    · exact hP_0_1_17_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_33_1
    · exact hP_0_1_33_49
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_33_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_49_1
    · exact hP_0_1_49_49
    · exact hP_0_1_49_81
    · exact hP_0_1_49_129
    · exact hP_0_1_49_145
    · exact hP_0_1_49_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_65_1
    · exact hP_0_1_65_49
    · exact hP_0_1_65_81
    · exact hP_0_1_65_129
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_81_1
    · exact hP_0_1_81_49
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_81_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_97_1
    · exact hP_0_1_97_49
    · exact hP_0_1_97_81
    · exact hP_0_1_97_129
    · exact hP_0_1_97_145
    · exact hP_0_1_97_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_113_1
    · exact hP_0_1_113_49
    · exact hP_0_1_113_81
    · exact hP_0_1_113_129
    · exact hP_0_1_113_145
    · exact hP_0_1_113_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_129_1
    · exact hP_0_1_129_49
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_129_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_145_1
    · exact hP_0_1_145_49
    · exact hP_0_1_145_81
    · exact hP_0_1_145_129
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_161_1
    · exact hP_0_1_161_49
    · exact hP_0_1_161_81
    · exact hP_0_1_161_129
    · exact hP_0_1_161_145
    · exact hP_0_1_161_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_177_1
    · exact hP_0_1_177_49
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_0_1_177_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_193_1
    · exact hP_0_1_193_49
    · exact hP_0_1_193_81
    · exact hP_0_1_193_129
    · exact hP_0_1_193_145
    · exact hP_0_1_193_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_209_1
    · exact hP_0_1_209_49
    · exact hP_0_1_209_81
    · exact hP_0_1_209_129
    · exact hP_0_1_209_145
    · exact hP_0_1_209_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_0_1_1
    split
    · exact hP_0_1_225_1
    · exact hP_0_1_225_49
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
