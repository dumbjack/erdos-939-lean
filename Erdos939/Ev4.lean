module
public import Erdos939.Ev4EvOK
public import Erdos939.Ev4Cov
public import Erdos939.Ev4P11_37
public import Erdos939.Ev4P11_69
public import Erdos939.Ev4P13_35
public import Erdos939.Ev4P13_67
public import Erdos939.Ev4P15_65
public import Erdos939.Ev4P17_31
public import Erdos939.Ev4P17_63
public import Erdos939.Ev4P19_29
public import Erdos939.Ev4P19_61
public import Erdos939.Ev4P19_93
public import Erdos939.Ev4P1_15
public import Erdos939.Ev4P1_47
public import Erdos939.Ev4P1_79
public import Erdos939.Ev4P21_59
public import Erdos939.Ev4P21_91
public import Erdos939.Ev4P23_25
public import Erdos939.Ev4P23_57
public import Erdos939.Ev4P25_55
public import Erdos939.Ev4P25_87
public import Erdos939.Ev4P27_53
public import Erdos939.Ev4P27_85
public import Erdos939.Ev4P29_51
public import Erdos939.Ev4P29_83
public import Erdos939.Ev4P31_49
public import Erdos939.Ev4P31_81
public import Erdos939.Ev4P33_79
public import Erdos939.Ev4P35_45
public import Erdos939.Ev4P35_77
public import Erdos939.Ev4P37_43
public import Erdos939.Ev4P37_75
public import Erdos939.Ev4P39_41
public import Erdos939.Ev4P39_73
public import Erdos939.Ev4P3_13
public import Erdos939.Ev4P3_77
public import Erdos939.Ev4P41_71
public import Erdos939.Ev4P43_69
public import Erdos939.Ev4P45_67
public import Erdos939.Ev4P49_63
public import Erdos939.Ev4P49_95
public import Erdos939.Ev4P51_61
public import Erdos939.Ev4P53_59
public import Erdos939.Ev4P53_91
public import Erdos939.Ev4P55_57
public import Erdos939.Ev4P59_85
public import Erdos939.Ev4P5_11
public import Erdos939.Ev4P5_43
public import Erdos939.Ev4P5_75
public import Erdos939.Ev4P61_83
public import Erdos939.Ev4P65_79
public import Erdos939.Ev4P67_77
public import Erdos939.Ev4P71_73
public import Erdos939.Ev4P7_41
public import Erdos939.Ev4P7_73
public import Erdos939.Ev4P7_9
public import Erdos939.Ev4P83_93
public import Erdos939.Ev4P85_91
public import Erdos939.Ev4P9_71
public import Erdos939.Ev4SB0
public import Erdos939.Ev4SB1
public import Erdos939.Ev4SB2
public import Erdos939.Ev4SB3

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4hPairs : ∀ ka kb, ka < 96 → kb < 96 → ka % 2 = 1 → kb % 2 = 1 →
    (ka + kb) % 32 = 16 → ¬ (ka % 3 = 0 ∧ kb % 3 = 0) → ka < kb →
    sumPairsOK (ev4Cm ((ka + kb) % 3)) (ev4O ka).values (ev4O kb).values := by
  intro ka kb hka hkb hoa hob hsm hn3 hlt
  by_cases h_0 : ka < 37
  · by_cases h_1 : ka < 19
    · by_cases h_2 : ka < 9
      · by_cases h_3 : ka < 5
        · by_cases h_4 : ka < 3
          · have hka_eq : ka = 1 := by omega
            subst hka_eq
            by_cases h_0 : kb < 47
            · have hkb_eq : kb = 15 := by omega
              subst hkb_eq; exact ev4p_1_15
            · by_cases h_1 : kb < 79
              · have hkb_eq : kb = 47 := by omega
                subst hkb_eq; exact ev4p_1_47
              · have hkb_eq : kb = 79 := by omega
                subst hkb_eq; exact ev4p_1_79
          · have hka_eq : ka = 3 := by omega
            subst hka_eq
            by_cases h_0 : kb < 77
            · have hkb_eq : kb = 13 := by omega
              subst hkb_eq; exact ev4p_3_13
            · have hkb_eq : kb = 77 := by omega
              subst hkb_eq; exact ev4p_3_77
        · by_cases h_5 : ka < 7
          · have hka_eq : ka = 5 := by omega
            subst hka_eq
            by_cases h_0 : kb < 43
            · have hkb_eq : kb = 11 := by omega
              subst hkb_eq; exact ev4p_5_11
            · by_cases h_1 : kb < 75
              · have hkb_eq : kb = 43 := by omega
                subst hkb_eq; exact ev4p_5_43
              · have hkb_eq : kb = 75 := by omega
                subst hkb_eq; exact ev4p_5_75
          · have hka_eq : ka = 7 := by omega
            subst hka_eq
            by_cases h_0 : kb < 41
            · have hkb_eq : kb = 9 := by omega
              subst hkb_eq; exact ev4p_7_9
            · by_cases h_1 : kb < 73
              · have hkb_eq : kb = 41 := by omega
                subst hkb_eq; exact ev4p_7_41
              · have hkb_eq : kb = 73 := by omega
                subst hkb_eq; exact ev4p_7_73
      · by_cases h_6 : ka < 13
        · by_cases h_7 : ka < 11
          · have hka_eq : ka = 9 := by omega
            subst hka_eq
            have hkb_eq : kb = 71 := by omega
            subst hkb_eq; exact ev4p_9_71
          · have hka_eq : ka = 11 := by omega
            subst hka_eq
            by_cases h_0 : kb < 69
            · have hkb_eq : kb = 37 := by omega
              subst hkb_eq; exact ev4p_11_37
            · have hkb_eq : kb = 69 := by omega
              subst hkb_eq; exact ev4p_11_69
        · by_cases h_8 : ka < 15
          · have hka_eq : ka = 13 := by omega
            subst hka_eq
            by_cases h_0 : kb < 67
            · have hkb_eq : kb = 35 := by omega
              subst hkb_eq; exact ev4p_13_35
            · have hkb_eq : kb = 67 := by omega
              subst hkb_eq; exact ev4p_13_67
          · by_cases h_9 : ka < 17
            · have hka_eq : ka = 15 := by omega
              subst hka_eq
              have hkb_eq : kb = 65 := by omega
              subst hkb_eq; exact ev4p_15_65
            · have hka_eq : ka = 17 := by omega
              subst hka_eq
              by_cases h_0 : kb < 63
              · have hkb_eq : kb = 31 := by omega
                subst hkb_eq; exact ev4p_17_31
              · by_cases h_1 : kb < 95
                · have hkb_eq : kb = 63 := by omega
                  subst hkb_eq; exact ev4p_17_63
                · have hkb_eq : kb = 95 := by omega
                  subst hkb_eq; exact ev4p_17_95
    · by_cases h_10 : ka < 27
      · by_cases h_11 : ka < 23
        · by_cases h_12 : ka < 21
          · have hka_eq : ka = 19 := by omega
            subst hka_eq
            by_cases h_0 : kb < 61
            · have hkb_eq : kb = 29 := by omega
              subst hkb_eq; exact ev4p_19_29
            · by_cases h_1 : kb < 93
              · have hkb_eq : kb = 61 := by omega
                subst hkb_eq; exact ev4p_19_61
              · have hkb_eq : kb = 93 := by omega
                subst hkb_eq; exact ev4p_19_93
          · have hka_eq : ka = 21 := by omega
            subst hka_eq
            by_cases h_0 : kb < 91
            · have hkb_eq : kb = 59 := by omega
              subst hkb_eq; exact ev4p_21_59
            · have hkb_eq : kb = 91 := by omega
              subst hkb_eq; exact ev4p_21_91
        · by_cases h_13 : ka < 25
          · have hka_eq : ka = 23 := by omega
            subst hka_eq
            by_cases h_0 : kb < 57
            · have hkb_eq : kb = 25 := by omega
              subst hkb_eq; exact ev4p_23_25
            · by_cases h_1 : kb < 89
              · have hkb_eq : kb = 57 := by omega
                subst hkb_eq; exact ev4p_23_57
              · have hkb_eq : kb = 89 := by omega
                subst hkb_eq; exact ev4p_23_89
          · have hka_eq : ka = 25 := by omega
            subst hka_eq
            by_cases h_0 : kb < 87
            · have hkb_eq : kb = 55 := by omega
              subst hkb_eq; exact ev4p_25_55
            · have hkb_eq : kb = 87 := by omega
              subst hkb_eq; exact ev4p_25_87
      · by_cases h_14 : ka < 31
        · by_cases h_15 : ka < 29
          · have hka_eq : ka = 27 := by omega
            subst hka_eq
            by_cases h_0 : kb < 85
            · have hkb_eq : kb = 53 := by omega
              subst hkb_eq; exact ev4p_27_53
            · have hkb_eq : kb = 85 := by omega
              subst hkb_eq; exact ev4p_27_85
          · have hka_eq : ka = 29 := by omega
            subst hka_eq
            by_cases h_0 : kb < 83
            · have hkb_eq : kb = 51 := by omega
              subst hkb_eq; exact ev4p_29_51
            · have hkb_eq : kb = 83 := by omega
              subst hkb_eq; exact ev4p_29_83
        · by_cases h_16 : ka < 33
          · have hka_eq : ka = 31 := by omega
            subst hka_eq
            by_cases h_0 : kb < 81
            · have hkb_eq : kb = 49 := by omega
              subst hkb_eq; exact ev4p_31_49
            · have hkb_eq : kb = 81 := by omega
              subst hkb_eq; exact ev4p_31_81
          · by_cases h_17 : ka < 35
            · have hka_eq : ka = 33 := by omega
              subst hka_eq
              by_cases h_0 : kb < 79
              · have hkb_eq : kb = 47 := by omega
                subst hkb_eq; exact ev4p_33_47
              · have hkb_eq : kb = 79 := by omega
                subst hkb_eq; exact ev4p_33_79
            · have hka_eq : ka = 35 := by omega
              subst hka_eq
              by_cases h_0 : kb < 77
              · have hkb_eq : kb = 45 := by omega
                subst hkb_eq; exact ev4p_35_45
              · have hkb_eq : kb = 77 := by omega
                subst hkb_eq; exact ev4p_35_77
  · by_cases h_18 : ka < 55
    · by_cases h_19 : ka < 45
      · by_cases h_20 : ka < 41
        · by_cases h_21 : ka < 39
          · have hka_eq : ka = 37 := by omega
            subst hka_eq
            by_cases h_0 : kb < 75
            · have hkb_eq : kb = 43 := by omega
              subst hkb_eq; exact ev4p_37_43
            · have hkb_eq : kb = 75 := by omega
              subst hkb_eq; exact ev4p_37_75
          · have hka_eq : ka = 39 := by omega
            subst hka_eq
            by_cases h_0 : kb < 73
            · have hkb_eq : kb = 41 := by omega
              subst hkb_eq; exact ev4p_39_41
            · have hkb_eq : kb = 73 := by omega
              subst hkb_eq; exact ev4p_39_73
        · by_cases h_22 : ka < 43
          · have hka_eq : ka = 41 := by omega
            subst hka_eq
            have hkb_eq : kb = 71 := by omega
            subst hkb_eq; exact ev4p_41_71
          · have hka_eq : ka = 43 := by omega
            subst hka_eq
            have hkb_eq : kb = 69 := by omega
            subst hkb_eq; exact ev4p_43_69
      · by_cases h_23 : ka < 49
        · by_cases h_24 : ka < 47
          · have hka_eq : ka = 45 := by omega
            subst hka_eq
            have hkb_eq : kb = 67 := by omega
            subst hkb_eq; exact ev4p_45_67
          · have hka_eq : ka = 47 := by omega
            subst hka_eq
            have hkb_eq : kb = 65 := by omega
            subst hkb_eq; exact ev4p_47_65
        · by_cases h_25 : ka < 51
          · have hka_eq : ka = 49 := by omega
            subst hka_eq
            by_cases h_0 : kb < 95
            · have hkb_eq : kb = 63 := by omega
              subst hkb_eq; exact ev4p_49_63
            · have hkb_eq : kb = 95 := by omega
              subst hkb_eq; exact ev4p_49_95
          · by_cases h_26 : ka < 53
            · have hka_eq : ka = 51 := by omega
              subst hka_eq
              have hkb_eq : kb = 61 := by omega
              subst hkb_eq; exact ev4p_51_61
            · have hka_eq : ka = 53 := by omega
              subst hka_eq
              by_cases h_0 : kb < 91
              · have hkb_eq : kb = 59 := by omega
                subst hkb_eq; exact ev4p_53_59
              · have hkb_eq : kb = 91 := by omega
                subst hkb_eq; exact ev4p_53_91
    · by_cases h_27 : ka < 71
      · by_cases h_28 : ka < 61
        · by_cases h_29 : ka < 59
          · have hka_eq : ka = 55 := by omega
            subst hka_eq
            by_cases h_0 : kb < 89
            · have hkb_eq : kb = 57 := by omega
              subst hkb_eq; exact ev4p_55_57
            · have hkb_eq : kb = 89 := by omega
              subst hkb_eq; exact ev4p_55_89
          · have hka_eq : ka = 59 := by omega
            subst hka_eq
            have hkb_eq : kb = 85 := by omega
            subst hkb_eq; exact ev4p_59_85
        · by_cases h_30 : ka < 65
          · have hka_eq : ka = 61 := by omega
            subst hka_eq
            have hkb_eq : kb = 83 := by omega
            subst hkb_eq; exact ev4p_61_83
          · by_cases h_31 : ka < 67
            · have hka_eq : ka = 65 := by omega
              subst hka_eq
              have hkb_eq : kb = 79 := by omega
              subst hkb_eq; exact ev4p_65_79
            · have hka_eq : ka = 67 := by omega
              subst hka_eq
              have hkb_eq : kb = 77 := by omega
              subst hkb_eq; exact ev4p_67_77
      · by_cases h_32 : ka < 83
        · by_cases h_33 : ka < 81
          · have hka_eq : ka = 71 := by omega
            subst hka_eq
            have hkb_eq : kb = 73 := by omega
            subst hkb_eq; exact ev4p_71_73
          · have hka_eq : ka = 81 := by omega
            subst hka_eq
            have hkb_eq : kb = 95 := by omega
            subst hkb_eq; exact ev4p_81_95
        · by_cases h_34 : ka < 85
          · have hka_eq : ka = 83 := by omega
            subst hka_eq
            have hkb_eq : kb = 93 := by omega
            subst hkb_eq; exact ev4p_83_93
          · by_cases h_35 : ka < 87
            · have hka_eq : ka = 85 := by omega
              subst hka_eq
              have hkb_eq : kb = 91 := by omega
              subst hkb_eq; exact ev4p_85_91
            · have hka_eq : ka = 87 := by omega
              subst hka_eq
              have hkb_eq : kb = 89 := by omega
              subst hkb_eq; exact ev4p_87_89

theorem ev4_no_coprime_sum (a b c : Nat)
    (ha : ProductRep a) (hb : ProductRep b)
    (hm : ProductRep (c / 16))
    (hlo : 1125899906842624 ≤ c) (hhi : c < 288230376151711744)
    (hdiv : c % 16 = 0) (hndiv : c % 32 ≠ 0)
    (hg : a.gcd b = 1) : a + b ≠ c := by
  intro he
  exact even_v2_no_sum_of_div (shift := 16) (by decide) (by decide) hdiv hndiv hg he
    fun m hm_eq hao hbo hmo =>
      even_v2_no_coprime_sum (shift := 16) (MOD := 96) (mLo := 70368744177664) (mHi := 18014398509481984) (HI := 288230376151711744)
        (by decide) (by decide) (by decide) ev4O ev4C ev4Cm ev4hCm ev4complete ev4hPairs
        ha hb (hm_eq ▸ hm) hao hbo hmo (by omega) (by omega) (by omega) (by omega) hg
end JSP000780.Finite
