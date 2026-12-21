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
public import Erdos939.CNsBand
public import Erdos939.ONsAll
public import Erdos939.SB_1_3_1
public import Erdos939.SB_1_3_11
public import Erdos939.SB_1_3_13
public import Erdos939.SB_1_3_15
public import Erdos939.SB_1_3_3
public import Erdos939.SB_1_3_5
public import Erdos939.SB_1_3_7

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem hBuck_1_3 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1)
    (hblo : 360287970189640 ≤ b) (hbhi : b < 4611686018427387904) (hA : IsABand 1 3 (a % 240) a)
    (hb : (oNsAll (b % 240)).has b = true) (hc : (cNsBand 1 (c % 240)).has c = true) : False := by
  have h16eq : b % 16 = c % 16 := by omega
  have hr16 : b % 16 = 1 ∨ b % 16 = 3 ∨ b % 16 = 5 ∨ b % 16 = 7 ∨ b % 16 = 9 ∨ b % 16 = 11 ∨ b % 16 = 13 ∨ b % 16 = 15 := by omega
  rcases hr16 with hr | hr | hr | hr | hr | hr | hr | hr
  · have hcr : c % 16 = 1 := by omega
    refine hSB_1_3_1 ha0 he hg ha16 hr hcr hA ?_ ?_
    · have hbm : b % 240 = 1 ∨ b % 240 = 17 ∨ b % 240 = 33 ∨ b % 240 = 49 ∨ b % 240 = 65 ∨ b % 240 = 81 ∨ b % 240 = 97 ∨ b % 240 = 113 ∨ b % 240 = 129 ∨ b % 240 = 145 ∨ b % 240 = 161 ∨ b % 240 = 177 ∨ b % 240 = 193 ∨ b % 240 = 209 ∨ b % 240 = 225 := by omega
      rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_1 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_17 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_33 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_49 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_65 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_81 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_97 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_113 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_129 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_145 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_161 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_177 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_193 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_209 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_225 (SearchTree.has_sound _ b hb) hblo hbhi
    · have hcm : c % 240 = 1 ∨ c % 240 = 17 ∨ c % 240 = 33 ∨ c % 240 = 49 ∨ c % 240 = 65 ∨ c % 240 = 81 ∨ c % 240 = 97 ∨ c % 240 = 113 ∨ c % 240 = 129 ∨ c % 240 = 145 ∨ c % 240 = 161 ∨ c % 240 = 177 ∨ c % 240 = 193 ∨ c % 240 = 209 ∨ c % 240 = 225 := by omega
      rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
  · have hcr : c % 16 = 3 := by omega
    refine hSB_1_3_3 ha0 he hg ha16 hr hcr hA ?_ ?_
    · have hbm : b % 240 = 3 ∨ b % 240 = 19 ∨ b % 240 = 35 ∨ b % 240 = 51 ∨ b % 240 = 67 ∨ b % 240 = 83 ∨ b % 240 = 99 ∨ b % 240 = 115 ∨ b % 240 = 131 ∨ b % 240 = 147 ∨ b % 240 = 163 ∨ b % 240 = 179 ∨ b % 240 = 195 ∨ b % 240 = 211 ∨ b % 240 = 227 := by omega
      rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_3 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_19 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_35 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_51 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_67 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_83 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_99 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_115 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_131 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_147 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_163 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_179 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_195 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_211 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_227 (SearchTree.has_sound _ b hb) hblo hbhi
    · have hcm : c % 240 = 3 ∨ c % 240 = 19 ∨ c % 240 = 35 ∨ c % 240 = 51 ∨ c % 240 = 67 ∨ c % 240 = 83 ∨ c % 240 = 99 ∨ c % 240 = 115 ∨ c % 240 = 131 ∨ c % 240 = 147 ∨ c % 240 = 163 ∨ c % 240 = 179 ∨ c % 240 = 195 ∨ c % 240 = 211 ∨ c % 240 = 227 := by omega
      rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
  · have hcr : c % 16 = 5 := by omega
    refine hSB_1_3_5 ha0 he hg ha16 hr hcr hA ?_ ?_
    · have hbm : b % 240 = 5 ∨ b % 240 = 21 ∨ b % 240 = 37 ∨ b % 240 = 53 ∨ b % 240 = 69 ∨ b % 240 = 85 ∨ b % 240 = 101 ∨ b % 240 = 117 ∨ b % 240 = 133 ∨ b % 240 = 149 ∨ b % 240 = 165 ∨ b % 240 = 181 ∨ b % 240 = 197 ∨ b % 240 = 213 ∨ b % 240 = 229 := by omega
      rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_5 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_21 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_37 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_53 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_69 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_85 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_101 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_117 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_133 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_149 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_165 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_181 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_197 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_213 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_229 (SearchTree.has_sound _ b hb) hblo hbhi
    · have hcm : c % 240 = 5 ∨ c % 240 = 21 ∨ c % 240 = 37 ∨ c % 240 = 53 ∨ c % 240 = 69 ∨ c % 240 = 85 ∨ c % 240 = 101 ∨ c % 240 = 117 ∨ c % 240 = 133 ∨ c % 240 = 149 ∨ c % 240 = 165 ∨ c % 240 = 181 ∨ c % 240 = 197 ∨ c % 240 = 213 ∨ c % 240 = 229 := by omega
      rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
  · have hcr : c % 16 = 7 := by omega
    refine hSB_1_3_7 ha0 he hg ha16 hr hcr hA ?_ ?_
    · have hbm : b % 240 = 7 ∨ b % 240 = 23 ∨ b % 240 = 39 ∨ b % 240 = 55 ∨ b % 240 = 71 ∨ b % 240 = 87 ∨ b % 240 = 103 ∨ b % 240 = 119 ∨ b % 240 = 135 ∨ b % 240 = 151 ∨ b % 240 = 167 ∨ b % 240 = 183 ∨ b % 240 = 199 ∨ b % 240 = 215 ∨ b % 240 = 231 := by omega
      rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_7 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_23 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_39 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_55 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_71 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_87 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_103 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_119 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_135 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_151 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_167 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_183 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_199 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_215 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_231 (SearchTree.has_sound _ b hb) hblo hbhi
    · have hcm : c % 240 = 7 ∨ c % 240 = 23 ∨ c % 240 = 39 ∨ c % 240 = 55 ∨ c % 240 = 71 ∨ c % 240 = 87 ∨ c % 240 = 103 ∨ c % 240 = 119 ∨ c % 240 = 135 ∨ c % 240 = 151 ∨ c % 240 = 167 ∨ c % 240 = 183 ∨ c % 240 = 199 ∨ c % 240 = 215 ∨ c % 240 = 231 := by omega
      rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
  · have hcr : c % 16 = 9 := by omega
    have hcm : c % 240 = 9 ∨ c % 240 = 25 ∨ c % 240 = 41 ∨ c % 240 = 57 ∨ c % 240 = 73 ∨ c % 240 = 89 ∨ c % 240 = 105 ∨ c % 240 = 121 ∨ c % 240 = 137 ∨ c % 240 = 153 ∨ c % 240 = 169 ∨ c % 240 = 185 ∨ c % 240 = 201 ∨ c % 240 = 217 ∨ c % 240 = 233 := by omega
    rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hc; exact False.elim (Bool.false_ne_true hc))
  · have hcr : c % 16 = 11 := by omega
    refine hSB_1_3_11 ha0 he hg ha16 hr hcr hA ?_ ?_
    · have hbm : b % 240 = 11 ∨ b % 240 = 27 ∨ b % 240 = 43 ∨ b % 240 = 59 ∨ b % 240 = 75 ∨ b % 240 = 91 ∨ b % 240 = 107 ∨ b % 240 = 123 ∨ b % 240 = 139 ∨ b % 240 = 155 ∨ b % 240 = 171 ∨ b % 240 = 187 ∨ b % 240 = 203 ∨ b % 240 = 219 ∨ b % 240 = 235 := by omega
      rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_11 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_27 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_43 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_59 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_75 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_91 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_107 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_123 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_139 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_155 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_171 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_187 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_203 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_219 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_235 (SearchTree.has_sound _ b hb) hblo hbhi
    · have hcm : c % 240 = 11 ∨ c % 240 = 27 ∨ c % 240 = 43 ∨ c % 240 = 59 ∨ c % 240 = 75 ∨ c % 240 = 91 ∨ c % 240 = 107 ∨ c % 240 = 123 ∨ c % 240 = 139 ∨ c % 240 = 155 ∨ c % 240 = 171 ∨ c % 240 = 187 ∨ c % 240 = 203 ∨ c % 240 = 219 ∨ c % 240 = 235 := by omega
      rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
  · have hcr : c % 16 = 13 := by omega
    refine hSB_1_3_13 ha0 he hg ha16 hr hcr hA ?_ ?_
    · have hbm : b % 240 = 13 ∨ b % 240 = 29 ∨ b % 240 = 45 ∨ b % 240 = 61 ∨ b % 240 = 77 ∨ b % 240 = 93 ∨ b % 240 = 109 ∨ b % 240 = 125 ∨ b % 240 = 141 ∨ b % 240 = 157 ∨ b % 240 = 173 ∨ b % 240 = 189 ∨ b % 240 = 205 ∨ b % 240 = 221 ∨ b % 240 = 237 := by omega
      rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_13 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_29 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_45 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_61 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_77 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_93 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_109 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_125 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_141 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_157 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_173 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_189 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_205 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_221 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_237 (SearchTree.has_sound _ b hb) hblo hbhi
    · have hcm : c % 240 = 13 ∨ c % 240 = 29 ∨ c % 240 = 45 ∨ c % 240 = 61 ∨ c % 240 = 77 ∨ c % 240 = 93 ∨ c % 240 = 109 ∨ c % 240 = 125 ∨ c % 240 = 141 ∨ c % 240 = 157 ∨ c % 240 = 173 ∨ c % 240 = 189 ∨ c % 240 = 205 ∨ c % 240 = 221 ∨ c % 240 = 237 := by omega
      rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
  · have hcr : c % 16 = 15 := by omega
    refine hSB_1_3_15 ha0 he hg ha16 hr hcr hA ?_ ?_
    · have hbm : b % 240 = 15 ∨ b % 240 = 31 ∨ b % 240 = 47 ∨ b % 240 = 63 ∨ b % 240 = 79 ∨ b % 240 = 95 ∨ b % 240 = 111 ∨ b % 240 = 127 ∨ b % 240 = 143 ∨ b % 240 = 159 ∨ b % 240 = 175 ∨ b % 240 = 191 ∨ b % 240 = 207 ∨ b % 240 = 223 ∨ b % 240 = 239 := by omega
      rcases hbm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_15 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_31 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_47 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_63 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_79 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_95 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_111 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_127 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_143 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_159 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_175 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_191 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_207 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_223 (SearchTree.has_sound _ b hb) hblo hbhi
      · rw [h] at hb ⊢; exact bandSplitOK_sound hBS_1_1_239 (SearchTree.has_sound _ b hb) hblo hbhi
    · have hcm : c % 240 = 15 ∨ c % 240 = 31 ∨ c % 240 = 47 ∨ c % 240 = 63 ∨ c % 240 = 79 ∨ c % 240 = 95 ∨ c % 240 = 111 ∨ c % 240 = 127 ∨ c % 240 = 143 ∨ c % 240 = 159 ∨ c % 240 = 175 ∨ c % 240 = 191 ∨ c % 240 = 207 ∨ c % 240 = 223 ∨ c % 240 = 239 := by omega
      rcases hcm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [h] at hc ⊢; exact SearchTree.has_sound _ c hc
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
      · rw [h] at hc; exact False.elim (Bool.false_ne_true hc)
end JSP000780.Finite
