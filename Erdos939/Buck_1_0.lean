module
public import Erdos939.ADefs
public import Erdos939.BSplit_18
public import Erdos939.BSplit_19
public import Erdos939.BSplit_20
public import Erdos939.BSplit_21
public import Erdos939.BSplit_22
public import Erdos939.BSplit_23
public import Erdos939.BSplit_24
public import Erdos939.BSplit_25
public import Erdos939.BSplit_26
public import Erdos939.BSplit_27
public import Erdos939.CSqBand
public import Erdos939.ONsAll
public import Erdos939.SB_1_0_1
public import Erdos939.SB_1_0_9
public import Erdos939.Sub178

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBuck_1_0 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1)
    (hblo : 360287970189640 ≤ b) (hbhi : b < 4611686018427387904) (hA : IsABand 1 1 (a % 240) a)
    (hb : (oNsAll (b % 240)).has b = true) (hc : (cSqBand 1 (c % 240)).has c = true) (hsub : ∀ d, d ∣ b → d % 8 = 1 ∨ d % 8 = 7) : False := by
  have h16eq : b % 16 = c % 16 := by omega
  have hr16 : b % 16 = 1 ∨ b % 16 = 3 ∨ b % 16 = 5 ∨ b % 16 = 7 ∨ b % 16 = 9 ∨ b % 16 = 11 ∨ b % 16 = 13 ∨ b % 16 = 15 := by omega
  rcases hr16 with hr | hr | hr | hr | hr | hr | hr | hr
  · have hcr : c % 16 = 1 := by omega
    refine hSB_1_0_1 ha0 he hg ha16 hr hcr hA ?_ ?_
    · have hbm : b % 240 = 1 ∨ b % 240 = 17 ∨ b % 240 = 33 ∨ b % 240 = 49 ∨ b % 240 = 65 ∨ b % 240 = 81 ∨ b % 240 = 97 ∨ b % 240 = 113 ∨ b % 240 = 129 ∨ b % 240 = 145 ∨ b % 240 = 161 ∨ b % 240 = 177 ∨ b % 240 = 193 ∨ b % 240 = 209 ∨ b % 240 = 225 := by omega
      rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_1 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_1 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_17 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_17 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_49 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_49 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_97 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_97 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_113 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_113 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_161 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_161 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_193 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_193 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_209 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_209 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega
    · have hcm : c % 240 = 1 ∨ c % 240 = 17 ∨ c % 240 = 33 ∨ c % 240 = 49 ∨ c % 240 = 65 ∨ c % 240 = 81 ∨ c % 240 = 97 ∨ c % 240 = 113 ∨ c % 240 = 129 ∨ c % 240 = 145 ∨ c % 240 = 161 ∨ c % 240 = 177 ∨ c % 240 = 193 ∨ c % 240 = 209 ∨ c % 240 = 225 := by omega
      rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
  · have hcr : c % 16 = 3 := by omega
    have hcm : c % 240 = 3 ∨ c % 240 = 19 ∨ c % 240 = 35 ∨ c % 240 = 51 ∨ c % 240 = 67 ∨ c % 240 = 83 ∨ c % 240 = 99 ∨ c % 240 = 115 ∨ c % 240 = 131 ∨ c % 240 = 147 ∨ c % 240 = 163 ∨ c % 240 = 179 ∨ c % 240 = 195 ∨ c % 240 = 211 ∨ c % 240 = 227 := by omega
    rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hc; exact False.elim (Bool.false_ne_true hc))
  · have hcr : c % 16 = 5 := by omega
    have hcm : c % 240 = 5 ∨ c % 240 = 21 ∨ c % 240 = 37 ∨ c % 240 = 53 ∨ c % 240 = 69 ∨ c % 240 = 85 ∨ c % 240 = 101 ∨ c % 240 = 117 ∨ c % 240 = 133 ∨ c % 240 = 149 ∨ c % 240 = 165 ∨ c % 240 = 181 ∨ c % 240 = 197 ∨ c % 240 = 213 ∨ c % 240 = 229 := by omega
    rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hc; exact False.elim (Bool.false_ne_true hc))
  · have hcr : c % 16 = 7 := by omega
    have hcm : c % 240 = 7 ∨ c % 240 = 23 ∨ c % 240 = 39 ∨ c % 240 = 55 ∨ c % 240 = 71 ∨ c % 240 = 87 ∨ c % 240 = 103 ∨ c % 240 = 119 ∨ c % 240 = 135 ∨ c % 240 = 151 ∨ c % 240 = 167 ∨ c % 240 = 183 ∨ c % 240 = 199 ∨ c % 240 = 215 ∨ c % 240 = 231 := by omega
    rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hc; exact False.elim (Bool.false_ne_true hc))
  · have hcr : c % 16 = 9 := by omega
    refine hSB_1_0_9 ha0 he hg ha16 hr hcr hA ?_ ?_
    · have hbm : b % 240 = 9 ∨ b % 240 = 25 ∨ b % 240 = 41 ∨ b % 240 = 57 ∨ b % 240 = 73 ∨ b % 240 = 89 ∨ b % 240 = 105 ∨ b % 240 = 121 ∨ b % 240 = 137 ∨ b % 240 = 153 ∨ b % 240 = 169 ∨ b % 240 = 185 ∨ b % 240 = 201 ∨ b % 240 = 217 ∨ b % 240 = 233 := by omega
      rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_41 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_41 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_73 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_73 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_89 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_89 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_121 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_121 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_137 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_137 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_169 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_169 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · have := hsub 3 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_217 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_217 hb1 (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hb ⊢; have hb1 := bandSplitOK_sound hBS_1_1_233 (SearchTree.has_sound _ b hb) hblo hbhi; exact coverSubgroup_sound hBadSm_Sub178 hSub178_1_233 hb1 (fun d hd => decide_eq_true (hsub d hd))
    · have hcm : c % 240 = 9 ∨ c % 240 = 25 ∨ c % 240 = 41 ∨ c % 240 = 57 ∨ c % 240 = 73 ∨ c % 240 = 89 ∨ c % 240 = 105 ∨ c % 240 = 121 ∨ c % 240 = 137 ∨ c % 240 = 153 ∨ c % 240 = 169 ∨ c % 240 = 185 ∨ c % 240 = 201 ∨ c % 240 = 217 ∨ c % 240 = 233 := by omega
      rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
  · have hcr : c % 16 = 11 := by omega
    have hcm : c % 240 = 11 ∨ c % 240 = 27 ∨ c % 240 = 43 ∨ c % 240 = 59 ∨ c % 240 = 75 ∨ c % 240 = 91 ∨ c % 240 = 107 ∨ c % 240 = 123 ∨ c % 240 = 139 ∨ c % 240 = 155 ∨ c % 240 = 171 ∨ c % 240 = 187 ∨ c % 240 = 203 ∨ c % 240 = 219 ∨ c % 240 = 235 := by omega
    rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hc; exact False.elim (Bool.false_ne_true hc))
  · have hcr : c % 16 = 13 := by omega
    have hcm : c % 240 = 13 ∨ c % 240 = 29 ∨ c % 240 = 45 ∨ c % 240 = 61 ∨ c % 240 = 77 ∨ c % 240 = 93 ∨ c % 240 = 109 ∨ c % 240 = 125 ∨ c % 240 = 141 ∨ c % 240 = 157 ∨ c % 240 = 173 ∨ c % 240 = 189 ∨ c % 240 = 205 ∨ c % 240 = 221 ∨ c % 240 = 237 := by omega
    rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hc; exact False.elim (Bool.false_ne_true hc))
  · have hcr : c % 16 = 15 := by omega
    have hcm : c % 240 = 15 ∨ c % 240 = 31 ∨ c % 240 = 47 ∨ c % 240 = 63 ∨ c % 240 = 79 ∨ c % 240 = 95 ∨ c % 240 = 111 ∨ c % 240 = 127 ∨ c % 240 = 143 ∨ c % 240 = 159 ∨ c % 240 = 175 ∨ c % 240 = 191 ∨ c % 240 = 207 ∨ c % 240 = 223 ∨ c % 240 = 239 := by omega
    rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hc; exact False.elim (Bool.false_ne_true hc))
end JSP000780.Finite
