import ADefs
import AWrap_1_2
import BT_1_1_0
import BT_1_1_10
import BT_1_1_11
import BT_1_1_12
import BT_1_1_13
import BT_1_1_14
import BT_1_1_3
import BT_1_1_5
import BT_1_1_6
import BT_1_1_7
import BT_1_1_8
import BT_1_1_9
import BmC_1_0_1
import BmC_1_0_145
import BmC_1_0_225
import BmC_1_0_81
import CT_1_0_0
import CT_1_0_1
import CT_1_0_2
import Mp_F_178
import Mp_F_179
import Mp_F_180
import Mp_F_181
import Mp_F_182
import Mp_F_183
import Mp_F_184
import Mp_F_185
import Mp_F_187
import Mp_F_188
import Mp_F_190
import Mp_F_191
import Mp_F_193
import Mp_F_194
import Mp_F_195
import Mp_F_198
import Mp_F_199
import Mp_F_200
import Mp_F_201
import Mp_F_202
import Mp_F_203
import Mp_F_205
import Mp_F_206
import Mp_F_207
import Mp_F_209
import Mp_F_210
import Mp_F_213
import Mp_F_214
import Mp_F_215
import Mp_F_216
import Mp_F_217
import Mp_F_218
import Mp_F_219
import Mp_F_220
import Mp_F_221
import Mp_F_222
import Mp_F_225
import Mp_F_227
import Mp_F_228
import Mp_F_229
import Mp_F_230
import Mp_F_231
import Mp_F_232
import Mp_F_233
import Mp_F_235
import Mp_F_236
import Mp_F_237
import Mp_F_238
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem hP_1_1_1_1 : NoCoprimeDiff (IsABand 1 2 0) bT_1_1_1.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_0 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_1_1_0,rM_1_1_1_1_1,rM_1_1_1_1_2] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_1_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_1_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_1_1_2) (fun hc => False.elim (List.not_mem_nil hc))))) (by decide))
private theorem hP_1_1_1_81 : NoCoprimeDiff (IsABand 1 2 80) bT_1_1_1.values cT_1_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_81 [rM_1_1_1_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_1_81_0) (by decide))
private theorem hP_1_1_1_145 : NoCoprimeDiff (IsABand 1 2 144) bT_1_1_1.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_1_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_1_145_0) (by decide))
private theorem hP_1_1_1_225 : NoCoprimeDiff (IsABand 1 2 224) bT_1_1_1.values cT_1_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_225 [rM_1_1_1_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_1_225_0) (by decide))
private theorem hP_1_1_17_1 : NoCoprimeDiff (IsABand 1 2 224) bT_1_1_17.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_17_1_0,rM_1_1_17_1_1,rM_1_1_17_1_2] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_17_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_17_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_17_1_2) (fun hc => False.elim (List.not_mem_nil hc))))) (by decide))
private theorem hP_1_1_17_81 : NoCoprimeDiff (IsABand 1 2 64) bT_1_1_17.values cT_1_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_81 [rM_1_1_17_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_17_81_0) (by decide))
private theorem hP_1_1_17_145 : NoCoprimeDiff (IsABand 1 2 128) bT_1_1_17.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_17_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_17_145_0) (by decide))
private theorem hP_1_1_17_225 : NoCoprimeDiff (IsABand 1 2 208) bT_1_1_17.values cT_1_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_225 [rM_1_1_17_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_17_225_0) (by decide))
private theorem hP_1_1_33_1 : NoCoprimeDiff (IsABand 1 2 208) bT_1_1_33.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_33_1_0,rM_1_1_33_1_1,rM_1_1_33_1_2,rM_1_1_33_1_3,rM_1_1_33_1_4] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_33_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_33_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_33_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_33_1_3) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_33_1_4) (fun hc => False.elim (List.not_mem_nil hc))))))) (by decide))
private theorem hP_1_1_33_145 : NoCoprimeDiff (IsABand 1 2 112) bT_1_1_33.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_33_145_0,rM_1_1_33_145_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_33_145_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_33_145_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_49_1 : NoCoprimeDiff (IsABand 1 2 192) bT_1_1_49.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_49_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_49_1_0) (by decide))
private theorem hP_1_1_49_81 : NoCoprimeDiff (IsABand 1 2 32) bT_1_1_49.values cT_1_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_81 [rM_1_1_49_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_49_81_0) (by decide))
private theorem hP_1_1_49_145 : NoCoprimeDiff (IsABand 1 2 96) bT_1_1_49.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_49_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_49_145_0) (by decide))
private theorem hP_1_1_49_225 : NoCoprimeDiff (IsABand 1 2 176) bT_1_1_49.values cT_1_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_225 [rM_1_1_49_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_49_225_0) (by decide))
private theorem hP_1_1_65_1 : NoCoprimeDiff (IsABand 1 2 176) bT_1_1_65.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_65_1_0,rM_1_1_65_1_1,rM_1_1_65_1_2] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_65_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_65_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_65_1_2) (fun hc => False.elim (List.not_mem_nil hc))))) (by decide))
private theorem hP_1_1_65_81 : NoCoprimeDiff (IsABand 1 2 16) bT_1_1_65.values cT_1_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_81 [rM_1_1_65_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_65_81_0) (by decide))
private theorem hP_1_1_81_1 : NoCoprimeDiff (IsABand 1 2 160) bT_1_1_81.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_81_1_0,rM_1_1_81_1_1,rM_1_1_81_1_2] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_81_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_81_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_81_1_2) (fun hc => False.elim (List.not_mem_nil hc))))) (by decide))
private theorem hP_1_1_81_145 : NoCoprimeDiff (IsABand 1 2 64) bT_1_1_81.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_81_145_0,rM_1_1_81_145_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_81_145_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_81_145_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_97_1 : NoCoprimeDiff (IsABand 1 2 144) bT_1_1_97.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_144 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_97_1_0,rM_1_1_97_1_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_97_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_97_1_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_97_81 : NoCoprimeDiff (IsABand 1 2 224) bT_1_1_97.values cT_1_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_81 [rM_1_1_97_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_97_81_0) (by decide))
private theorem hP_1_1_97_145 : NoCoprimeDiff (IsABand 1 2 48) bT_1_1_97.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_97_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_97_145_0) (by decide))
private theorem hP_1_1_97_225 : NoCoprimeDiff (IsABand 1 2 128) bT_1_1_97.values cT_1_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_225 [rM_1_1_97_225_0,rM_1_1_97_225_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_97_225_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_97_225_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_113_1 : NoCoprimeDiff (IsABand 1 2 128) bT_1_1_113.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_113_1_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_113_1_0) (by decide))
private theorem hP_1_1_113_81 : NoCoprimeDiff (IsABand 1 2 208) bT_1_1_113.values cT_1_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_81 [rM_1_1_113_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_113_81_0) (by decide))
private theorem hP_1_1_113_145 : NoCoprimeDiff (IsABand 1 2 32) bT_1_1_113.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_113_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_113_145_0) (by decide))
private theorem hP_1_1_113_225 : NoCoprimeDiff (IsABand 1 2 112) bT_1_1_113.values cT_1_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_225 [rM_1_1_113_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_113_225_0) (by decide))
private theorem hP_1_1_129_1 : NoCoprimeDiff (IsABand 1 2 112) bT_1_1_129.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_129_1_0,rM_1_1_129_1_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_129_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_129_1_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_129_145 : NoCoprimeDiff (IsABand 1 2 16) bT_1_1_129.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_129_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_129_145_0) (by decide))
private theorem hP_1_1_145_1 : NoCoprimeDiff (IsABand 1 2 96) bT_1_1_145.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_96 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_145_1_0,rM_1_1_145_1_1,rM_1_1_145_1_2,rM_1_1_145_1_3] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_145_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_145_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_145_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_145_1_3) (fun hc => False.elim (List.not_mem_nil hc)))))) (by decide))
private theorem hP_1_1_145_81 : NoCoprimeDiff (IsABand 1 2 176) bT_1_1_145.values cT_1_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_81 [rM_1_1_145_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_145_81_0) (by decide))
private theorem hP_1_1_161_1 : NoCoprimeDiff (IsABand 1 2 80) bT_1_1_161.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_80 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_161_1_0,rM_1_1_161_1_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_161_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_161_1_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_161_81 : NoCoprimeDiff (IsABand 1 2 160) bT_1_1_161.values cT_1_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_160 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_81 [rM_1_1_161_81_0,rM_1_1_161_81_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_161_81_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_161_81_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_161_145 : NoCoprimeDiff (IsABand 1 2 224) bT_1_1_161.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_224 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_161_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_161_145_0) (by decide))
private theorem hP_1_1_161_225 : NoCoprimeDiff (IsABand 1 2 64) bT_1_1_161.values cT_1_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_225 [rM_1_1_161_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_161_225_0) (by decide))
private theorem hP_1_1_177_1 : NoCoprimeDiff (IsABand 1 2 64) bT_1_1_177.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_64 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_177_1_0,rM_1_1_177_1_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_177_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_177_1_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_177_145 : NoCoprimeDiff (IsABand 1 2 208) bT_1_1_177.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_208 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_177_145_0,rM_1_1_177_145_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_177_145_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_177_145_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_193_1 : NoCoprimeDiff (IsABand 1 2 48) bT_1_1_193.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_48 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_193_1_0,rM_1_1_193_1_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_193_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_193_1_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_193_81 : NoCoprimeDiff (IsABand 1 2 128) bT_1_1_193.values cT_1_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_128 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_81 [rM_1_1_193_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_193_81_0) (by decide))
private theorem hP_1_1_193_145 : NoCoprimeDiff (IsABand 1 2 192) bT_1_1_193.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_192 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_193_145_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_193_145_0) (by decide))
private theorem hP_1_1_193_225 : NoCoprimeDiff (IsABand 1 2 32) bT_1_1_193.values cT_1_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_225 [rM_1_1_193_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_193_225_0) (by decide))
private theorem hP_1_1_209_1 : NoCoprimeDiff (IsABand 1 2 32) bT_1_1_209.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_32 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_209_1_0,rM_1_1_209_1_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_209_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_209_1_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_209_81 : NoCoprimeDiff (IsABand 1 2 112) bT_1_1_209.values cT_1_0_81.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_112 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_81 [rM_1_1_209_81_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_209_81_0) (by decide))
private theorem hP_1_1_209_145 : NoCoprimeDiff (IsABand 1 2 176) bT_1_1_209.values cT_1_0_145.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_176 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_145 [rM_1_1_209_145_0,rM_1_1_209_145_1] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_209_145_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_209_145_1) (fun hc => False.elim (List.not_mem_nil hc)))) (by decide))
private theorem hP_1_1_209_225 : NoCoprimeDiff (IsABand 1 2 16) bT_1_1_209.values cT_1_0_225.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_225 [rM_1_1_209_225_0] (fun ch hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hM_1_1_209_225_0) (by decide))
private theorem hP_1_1_225_1 : NoCoprimeDiff (IsABand 1 2 16) bT_1_1_225.values cT_1_0_1.values := noCoprimeDiff_mono (fun _ h => hAFwd_1_2_16 h) (noCoprimeDiff_of_fwd_chunks (by decide) hbC_1_0_1 [rM_1_1_225_1_0,rM_1_1_225_1_1,rM_1_1_225_1_2,rM_1_1_225_1_3] (fun _ hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_225_1_0) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_225_1_1) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_225_1_2) (fun hc => (List.mem_cons.mp hc).elim (fun he => he ▸ hM_1_1_225_1_3) (fun hc => False.elim (List.not_mem_nil hc)))))) (by decide))
def sbB_1_1_1 : Nat → List Nat
  | 1 => bT_1_1_1.values
  | 17 => bT_1_1_17.values
  | 33 => bT_1_1_33.values
  | 49 => bT_1_1_49.values
  | 65 => bT_1_1_65.values
  | 81 => bT_1_1_81.values
  | 97 => bT_1_1_97.values
  | 113 => bT_1_1_113.values
  | 129 => bT_1_1_129.values
  | 145 => bT_1_1_145.values
  | 161 => bT_1_1_161.values
  | 177 => bT_1_1_177.values
  | 193 => bT_1_1_193.values
  | 209 => bT_1_1_209.values
  | 225 => bT_1_1_225.values
  | _ => []
def sbC_1_1_1 : Nat → List Nat
  | 1 => cT_1_0_1.values
  | 81 => cT_1_0_81.values
  | 145 => cT_1_0_145.values
  | 225 => cT_1_0_225.values
  | _ => []
theorem hSB_1_1_1 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1) (ha16 : a % 16 = 0) (hb16 : b % 16 = 1) (hc16 : c % 16 = 1) (hA : IsABand 1 2 (a % 240) a) (hb : b ∈ sbB_1_1_1 (b % 240)) (hc : c ∈ sbC_1_1_1 (c % 240)) : False := by
  refine mod240_no_coprime_sum (P := IsABand 1 2) (B := sbB_1_1_1) (C := sbC_1_1_1) ?_ ha0 he hg ha16 (by omega) (by omega) hA hb hc
  intro rb rc _ _ _ _ _ hn3 hn5
  unfold sbB_1_1_1
  split
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_1_1
    · exact hP_1_1_1_81
    · exact hP_1_1_1_145
    · exact hP_1_1_1_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_17_1
    · exact hP_1_1_17_81
    · exact hP_1_1_17_145
    · exact hP_1_1_17_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_33_1
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_1_33_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_49_1
    · exact hP_1_1_49_81
    · exact hP_1_1_49_145
    · exact hP_1_1_49_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_65_1
    · exact hP_1_1_65_81
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_81_1
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_1_81_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_97_1
    · exact hP_1_1_97_81
    · exact hP_1_1_97_145
    · exact hP_1_1_97_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_113_1
    · exact hP_1_1_113_81
    · exact hP_1_1_113_145
    · exact hP_1_1_113_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_129_1
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_1_129_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_145_1
    · exact hP_1_1_145_81
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_161_1
    · exact hP_1_1_161_81
    · exact hP_1_1_161_145
    · exact hP_1_1_161_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_177_1
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact hP_1_1_177_145
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_193_1
    · exact hP_1_1_193_81
    · exact hP_1_1_193_145
    · exact hP_1_1_193_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_209_1
    · exact hP_1_1_209_81
    · exact hP_1_1_209_145
    · exact hP_1_1_209_225
    · exact noCoprimeDiff_empty_right
  · unfold sbC_1_1_1
    split
    · exact hP_1_1_225_1
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact absurd ⟨rfl, rfl⟩ hn5
    · exact absurd ⟨rfl, rfl⟩ hn3
    · exact noCoprimeDiff_empty_right
  · exact noCoprimeDiff_empty_left
end JSP000780.Finite
