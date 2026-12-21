module
public import Erdos939.ADefs
public import Erdos939.BSplit_0
public import Erdos939.BSplit_1
public import Erdos939.BSplit_2
public import Erdos939.BSplit_3
public import Erdos939.BSplit_4
public import Erdos939.CNsBand
public import Erdos939.OSqAll
public import Erdos939.SB_0_5_1
public import Erdos939.SB_0_5_9
public import Erdos939.Sub138

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBuck_0_5 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1)
    (hblo : 0 ≤ b) (hbhi : b < 36028797018963968) (hA : IsABand 0 1 (a % 240) a)
    (hb : (oSqAll (b % 240)).has b = true) (hc : (cNsBand 0 (c % 240)).has c = true) (hsub : ∀ d, d ∣ c → d % 8 = 1 ∨ d % 8 = 3) : False := by
  have h16eq : b % 16 = c % 16 := by omega
  have hr16 : b % 16 = 1 ∨ b % 16 = 3 ∨ b % 16 = 5 ∨ b % 16 = 7 ∨ b % 16 = 9 ∨ b % 16 = 11 ∨ b % 16 = 13 ∨ b % 16 = 15 := by omega
  rcases hr16 with hr | hr | hr | hr | hr | hr | hr | hr
  · have hcr : c % 16 = 1 := by omega
    refine hSB_0_5_1 ha0 he hg ha16 hr hcr hA ?_ ?_
    · have hbm : b % 240 = 1 ∨ b % 240 = 17 ∨ b % 240 = 33 ∨ b % 240 = 49 ∨ b % 240 = 65 ∨ b % 240 = 81 ∨ b % 240 = 97 ∨ b % 240 = 113 ∨ b % 240 = 129 ∨ b % 240 = 145 ∨ b % 240 = 161 ∨ b % 240 = 177 ∨ b % 240 = 193 ∨ b % 240 = 209 ∨ b % 240 = 225 := by omega
      rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_1 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_49 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_81 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_129 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_145 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_225 (SearchTree.has_sound _ b hb) hblo hbhi
    · have hcm : c % 240 = 1 ∨ c % 240 = 17 ∨ c % 240 = 33 ∨ c % 240 = 49 ∨ c % 240 = 65 ∨ c % 240 = 81 ∨ c % 240 = 97 ∨ c % 240 = 113 ∨ c % 240 = 129 ∨ c % 240 = 145 ∨ c % 240 = 161 ∨ c % 240 = 177 ∨ c % 240 = 193 ∨ c % 240 = 209 ∨ c % 240 = 225 := by omega
      rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact coverSubgroup_sound hBadSm_Sub138 hSub138_0_17 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hc ⊢; exact coverSubgroup_sound hBadSm_Sub138 hSub138_0_33 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact nomatch (coverSubgroup_sound hBadSm_Sub138 hSub138_0_97 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd)))
      · rw [h] at hc ⊢; exact coverSubgroup_sound hBadSm_Sub138 hSub138_0_113 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact coverSubgroup_sound hBadSm_Sub138 hSub138_0_177 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega
  · have hcr : c % 16 = 3 := by omega
    have hbm : b % 240 = 3 ∨ b % 240 = 19 ∨ b % 240 = 35 ∨ b % 240 = 51 ∨ b % 240 = 67 ∨ b % 240 = 83 ∨ b % 240 = 99 ∨ b % 240 = 115 ∨ b % 240 = 131 ∨ b % 240 = 147 ∨ b % 240 = 163 ∨ b % 240 = 179 ∨ b % 240 = 195 ∨ b % 240 = 211 ∨ b % 240 = 227 := by omega
    rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hb; exact False.elim (Bool.false_ne_true hb))
  · have hcr : c % 16 = 5 := by omega
    have hbm : b % 240 = 5 ∨ b % 240 = 21 ∨ b % 240 = 37 ∨ b % 240 = 53 ∨ b % 240 = 69 ∨ b % 240 = 85 ∨ b % 240 = 101 ∨ b % 240 = 117 ∨ b % 240 = 133 ∨ b % 240 = 149 ∨ b % 240 = 165 ∨ b % 240 = 181 ∨ b % 240 = 197 ∨ b % 240 = 213 ∨ b % 240 = 229 := by omega
    rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hb; exact False.elim (Bool.false_ne_true hb))
  · have hcr : c % 16 = 7 := by omega
    have hbm : b % 240 = 7 ∨ b % 240 = 23 ∨ b % 240 = 39 ∨ b % 240 = 55 ∨ b % 240 = 71 ∨ b % 240 = 87 ∨ b % 240 = 103 ∨ b % 240 = 119 ∨ b % 240 = 135 ∨ b % 240 = 151 ∨ b % 240 = 167 ∨ b % 240 = 183 ∨ b % 240 = 199 ∨ b % 240 = 215 ∨ b % 240 = 231 := by omega
    rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hb; exact False.elim (Bool.false_ne_true hb))
  · have hcr : c % 16 = 9 := by omega
    refine hSB_0_5_9 ha0 he hg ha16 hr hcr hA ?_ ?_
    · have hbm : b % 240 = 9 ∨ b % 240 = 25 ∨ b % 240 = 41 ∨ b % 240 = 57 ∨ b % 240 = 73 ∨ b % 240 = 89 ∨ b % 240 = 105 ∨ b % 240 = 121 ∨ b % 240 = 137 ∨ b % 240 = 153 ∨ b % 240 = 169 ∨ b % 240 = 185 ∨ b % 240 = 201 ∨ b % 240 = 217 ∨ b % 240 = 233 := by omega
      rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_9 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_25 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_105 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_121 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_169 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_0_0_201 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
      · rw [h] at hb; exact False.elim (Bool.false_ne_true hb)
    · have hcm : c % 240 = 9 ∨ c % 240 = 25 ∨ c % 240 = 41 ∨ c % 240 = 57 ∨ c % 240 = 73 ∨ c % 240 = 89 ∨ c % 240 = 105 ∨ c % 240 = 121 ∨ c % 240 = 137 ∨ c % 240 = 153 ∨ c % 240 = 169 ∨ c % 240 = 185 ∨ c % 240 = 201 ∨ c % 240 = 217 ∨ c % 240 = 233 := by omega
      rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hc ⊢; exact coverSubgroup_sound hBadSm_Sub138 hSub138_0_41 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hc ⊢; exact coverSubgroup_sound hBadSm_Sub138 hSub138_0_57 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hc ⊢; exact coverSubgroup_sound hBadSm_Sub138 hSub138_0_73 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hc; exact nomatch (coverSubgroup_sound hBadSm_Sub138 hSub138_0_89 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd)))
      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact nomatch (coverSubgroup_sound hBadSm_Sub138 hSub138_0_137 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd)))
      · rw [h] at hc ⊢; exact coverSubgroup_sound hBadSm_Sub138 hSub138_0_153 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · have := hsub 5 (Nat.dvd_of_mod_eq_zero (by omega)); omega
      · rw [h] at hc ⊢; exact coverSubgroup_sound hBadSm_Sub138 hSub138_0_201 (SearchTree.has_sound _ c hc) (fun d hd => decide_eq_true (hsub d hd))
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
  · have hcr : c % 16 = 11 := by omega
    have hbm : b % 240 = 11 ∨ b % 240 = 27 ∨ b % 240 = 43 ∨ b % 240 = 59 ∨ b % 240 = 75 ∨ b % 240 = 91 ∨ b % 240 = 107 ∨ b % 240 = 123 ∨ b % 240 = 139 ∨ b % 240 = 155 ∨ b % 240 = 171 ∨ b % 240 = 187 ∨ b % 240 = 203 ∨ b % 240 = 219 ∨ b % 240 = 235 := by omega
    rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hb; exact False.elim (Bool.false_ne_true hb))
  · have hcr : c % 16 = 13 := by omega
    have hbm : b % 240 = 13 ∨ b % 240 = 29 ∨ b % 240 = 45 ∨ b % 240 = 61 ∨ b % 240 = 77 ∨ b % 240 = 93 ∨ b % 240 = 109 ∨ b % 240 = 125 ∨ b % 240 = 141 ∨ b % 240 = 157 ∨ b % 240 = 173 ∨ b % 240 = 189 ∨ b % 240 = 205 ∨ b % 240 = 221 ∨ b % 240 = 237 := by omega
    rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hb; exact False.elim (Bool.false_ne_true hb))
  · have hcr : c % 16 = 15 := by omega
    have hbm : b % 240 = 15 ∨ b % 240 = 31 ∨ b % 240 = 47 ∨ b % 240 = 63 ∨ b % 240 = 79 ∨ b % 240 = 95 ∨ b % 240 = 111 ∨ b % 240 = 127 ∨ b % 240 = 143 ∨ b % 240 = 159 ∨ b % 240 = 175 ∨ b % 240 = 191 ∨ b % 240 = 207 ∨ b % 240 = 223 ∨ b % 240 = 239 := by omega
    rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hb; exact False.elim (Bool.false_ne_true hb))
end JSP000780.Finite
