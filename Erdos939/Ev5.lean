module
public import Erdos939.Ev5EvOK
public import Erdos939.Ev5Cov
public import Erdos939.Ev5P101_123
public import Erdos939.Ev5P103_121
public import Erdos939.Ev5P15_145
public import Erdos939.Ev5P169_183
public import Erdos939.Ev5P1_159
public import Erdos939.Ev5P25_135
public import Erdos939.Ev5P39_121
public import Erdos939.Ev5P3_29
public import Erdos939.Ev5P49_111
public import Erdos939.Ev5P51_173
public import Erdos939.Ev5P53_171
public import Erdos939.Ev5P55_105
public import Erdos939.Ev5P55_169
public import Erdos939.Ev5P57_103
public import Erdos939.Ev5P5_27
public import Erdos939.Ev5P63_97
public import Erdos939.Ev5P73_151
public import Erdos939.Ev5P73_87
public import Erdos939.Ev5P75_149
public import Erdos939.Ev5P77_147
public import Erdos939.Ev5P7_153
public import Erdos939.Ev5P7_25
public import Erdos939.Ev5P99_125
public import Erdos939.Ev5P9_151
public import Erdos939.Ev5SB0
public import Erdos939.Ev5SB1
public import Erdos939.Ev5SB10
public import Erdos939.Ev5SB11
public import Erdos939.Ev5SB12
public import Erdos939.Ev5SB13
public import Erdos939.Ev5SB14
public import Erdos939.Ev5SB15
public import Erdos939.Ev5SB16
public import Erdos939.Ev5SB17
public import Erdos939.Ev5SB18
public import Erdos939.Ev5SB19
public import Erdos939.Ev5SB2
public import Erdos939.Ev5SB20
public import Erdos939.Ev5SB21
public import Erdos939.Ev5SB22
public import Erdos939.Ev5SB23
public import Erdos939.Ev5SB24
public import Erdos939.Ev5SB25
public import Erdos939.Ev5SB26
public import Erdos939.Ev5SB27
public import Erdos939.Ev5SB28
public import Erdos939.Ev5SB29
public import Erdos939.Ev5SB3
public import Erdos939.Ev5SB30
public import Erdos939.Ev5SB31
public import Erdos939.Ev5SB32
public import Erdos939.Ev5SB33
public import Erdos939.Ev5SB4
public import Erdos939.Ev5SB5
public import Erdos939.Ev5SB6
public import Erdos939.Ev5SB7
public import Erdos939.Ev5SB8
public import Erdos939.Ev5SB9

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5hPairs : ∀ ka kb, ka < 192 → kb < 192 → ka % 2 = 1 → kb % 2 = 1 →
    (ka + kb) % 64 = 32 → ¬ (ka % 3 = 0 ∧ kb % 3 = 0) → ka < kb →
    sumPairsOK (ev5Cm ((ka + kb) % 3)) (ev5O ka).values (ev5O kb).values := by
  intro ka kb hka hkb hoa hob hsm hn3 hlt
  by_cases h_0 : ka < 75
  · by_cases h_1 : ka < 37
    · by_cases h_2 : ka < 19
      · by_cases h_3 : ka < 9
        · by_cases h_4 : ka < 5
          · by_cases h_5 : ka < 3
            · have hka_eq : ka = 1 := by omega
              subst hka_eq
              by_cases h_0 : kb < 95
              · have hkb_eq : kb = 31 := by omega
                subst hkb_eq; exact ev5p_1_31
              · by_cases h_1 : kb < 159
                · have hkb_eq : kb = 95 := by omega
                  subst hkb_eq; exact ev5p_1_95
                · have hkb_eq : kb = 159 := by omega
                  subst hkb_eq; exact ev5p_1_159
            · have hka_eq : ka = 3 := by omega
              subst hka_eq
              by_cases h_0 : kb < 157
              · have hkb_eq : kb = 29 := by omega
                subst hkb_eq; exact ev5p_3_29
              · have hkb_eq : kb = 157 := by omega
                subst hkb_eq; exact ev5p_3_157
          · by_cases h_6 : ka < 7
            · have hka_eq : ka = 5 := by omega
              subst hka_eq
              by_cases h_0 : kb < 91
              · have hkb_eq : kb = 27 := by omega
                subst hkb_eq; exact ev5p_5_27
              · by_cases h_1 : kb < 155
                · have hkb_eq : kb = 91 := by omega
                  subst hkb_eq; exact ev5p_5_91
                · have hkb_eq : kb = 155 := by omega
                  subst hkb_eq; exact ev5p_5_155
            · have hka_eq : ka = 7 := by omega
              subst hka_eq
              by_cases h_0 : kb < 89
              · have hkb_eq : kb = 25 := by omega
                subst hkb_eq; exact ev5p_7_25
              · by_cases h_1 : kb < 153
                · have hkb_eq : kb = 89 := by omega
                  subst hkb_eq; exact ev5p_7_89
                · have hkb_eq : kb = 153 := by omega
                  subst hkb_eq; exact ev5p_7_153
        · by_cases h_7 : ka < 13
          · by_cases h_8 : ka < 11
            · have hka_eq : ka = 9 := by omega
              subst hka_eq
              by_cases h_0 : kb < 151
              · have hkb_eq : kb = 23 := by omega
                subst hkb_eq; exact ev5p_9_23
              · have hkb_eq : kb = 151 := by omega
                subst hkb_eq; exact ev5p_9_151
            · have hka_eq : ka = 11 := by omega
              subst hka_eq
              by_cases h_0 : kb < 85
              · have hkb_eq : kb = 21 := by omega
                subst hkb_eq; exact ev5p_11_21
              · by_cases h_1 : kb < 149
                · have hkb_eq : kb = 85 := by omega
                  subst hkb_eq; exact ev5p_11_85
                · have hkb_eq : kb = 149 := by omega
                  subst hkb_eq; exact ev5p_11_149
          · by_cases h_9 : ka < 15
            · have hka_eq : ka = 13 := by omega
              subst hka_eq
              by_cases h_0 : kb < 83
              · have hkb_eq : kb = 19 := by omega
                subst hkb_eq; exact ev5p_13_19
              · by_cases h_1 : kb < 147
                · have hkb_eq : kb = 83 := by omega
                  subst hkb_eq; exact ev5p_13_83
                · have hkb_eq : kb = 147 := by omega
                  subst hkb_eq; exact ev5p_13_147
            · by_cases h_10 : ka < 17
              · have hka_eq : ka = 15 := by omega
                subst hka_eq
                by_cases h_0 : kb < 145
                · have hkb_eq : kb = 17 := by omega
                  subst hkb_eq; exact ev5p_15_17
                · have hkb_eq : kb = 145 := by omega
                  subst hkb_eq; exact ev5p_15_145
              · have hka_eq : ka = 17 := by omega
                subst hka_eq
                by_cases h_0 : kb < 143
                · have hkb_eq : kb = 79 := by omega
                  subst hkb_eq; exact ev5p_17_79
                · have hkb_eq : kb = 143 := by omega
                  subst hkb_eq; exact ev5p_17_143
      · by_cases h_11 : ka < 27
        · by_cases h_12 : ka < 23
          · by_cases h_13 : ka < 21
            · have hka_eq : ka = 19 := by omega
              subst hka_eq
              by_cases h_0 : kb < 141
              · have hkb_eq : kb = 77 := by omega
                subst hkb_eq; exact ev5p_19_77
              · have hkb_eq : kb = 141 := by omega
                subst hkb_eq; exact ev5p_19_141
            · have hka_eq : ka = 21 := by omega
              subst hka_eq
              have hkb_eq : kb = 139 := by omega
              subst hkb_eq; exact ev5p_21_139
          · by_cases h_14 : ka < 25
            · have hka_eq : ka = 23 := by omega
              subst hka_eq
              by_cases h_0 : kb < 137
              · have hkb_eq : kb = 73 := by omega
                subst hkb_eq; exact ev5p_23_73
              · have hkb_eq : kb = 137 := by omega
                subst hkb_eq; exact ev5p_23_137
            · have hka_eq : ka = 25 := by omega
              subst hka_eq
              by_cases h_0 : kb < 135
              · have hkb_eq : kb = 71 := by omega
                subst hkb_eq; exact ev5p_25_71
              · have hkb_eq : kb = 135 := by omega
                subst hkb_eq; exact ev5p_25_135
        · by_cases h_15 : ka < 31
          · by_cases h_16 : ka < 29
            · have hka_eq : ka = 27 := by omega
              subst hka_eq
              have hkb_eq : kb = 133 := by omega
              subst hkb_eq; exact ev5p_27_133
            · have hka_eq : ka = 29 := by omega
              subst hka_eq
              by_cases h_0 : kb < 131
              · have hkb_eq : kb = 67 := by omega
                subst hkb_eq; exact ev5p_29_67
              · have hkb_eq : kb = 131 := by omega
                subst hkb_eq; exact ev5p_29_131
          · by_cases h_17 : ka < 33
            · have hka_eq : ka = 31 := by omega
              subst hka_eq
              by_cases h_0 : kb < 129
              · have hkb_eq : kb = 65 := by omega
                subst hkb_eq; exact ev5p_31_65
              · have hkb_eq : kb = 129 := by omega
                subst hkb_eq; exact ev5p_31_129
            · by_cases h_18 : ka < 35
              · have hka_eq : ka = 33 := by omega
                subst hka_eq
                by_cases h_0 : kb < 191
                · have hkb_eq : kb = 127 := by omega
                  subst hkb_eq; exact ev5p_33_127
                · have hkb_eq : kb = 191 := by omega
                  subst hkb_eq; exact ev5p_33_191
              · have hka_eq : ka = 35 := by omega
                subst hka_eq
                by_cases h_0 : kb < 125
                · have hkb_eq : kb = 61 := by omega
                  subst hkb_eq; exact ev5p_35_61
                · by_cases h_1 : kb < 189
                  · have hkb_eq : kb = 125 := by omega
                    subst hkb_eq; exact ev5p_35_125
                  · have hkb_eq : kb = 189 := by omega
                    subst hkb_eq; exact ev5p_35_189
    · by_cases h_19 : ka < 55
      · by_cases h_20 : ka < 45
        · by_cases h_21 : ka < 41
          · by_cases h_22 : ka < 39
            · have hka_eq : ka = 37 := by omega
              subst hka_eq
              by_cases h_0 : kb < 123
              · have hkb_eq : kb = 59 := by omega
                subst hkb_eq; exact ev5p_37_59
              · by_cases h_1 : kb < 187
                · have hkb_eq : kb = 123 := by omega
                  subst hkb_eq; exact ev5p_37_123
                · have hkb_eq : kb = 187 := by omega
                  subst hkb_eq; exact ev5p_37_187
            · have hka_eq : ka = 39 := by omega
              subst hka_eq
              by_cases h_0 : kb < 185
              · have hkb_eq : kb = 121 := by omega
                subst hkb_eq; exact ev5p_39_121
              · have hkb_eq : kb = 185 := by omega
                subst hkb_eq; exact ev5p_39_185
          · by_cases h_23 : ka < 43
            · have hka_eq : ka = 41 := by omega
              subst hka_eq
              by_cases h_0 : kb < 119
              · have hkb_eq : kb = 55 := by omega
                subst hkb_eq; exact ev5p_41_55
              · by_cases h_1 : kb < 183
                · have hkb_eq : kb = 119 := by omega
                  subst hkb_eq; exact ev5p_41_119
                · have hkb_eq : kb = 183 := by omega
                  subst hkb_eq; exact ev5p_41_183
            · have hka_eq : ka = 43 := by omega
              subst hka_eq
              by_cases h_0 : kb < 117
              · have hkb_eq : kb = 53 := by omega
                subst hkb_eq; exact ev5p_43_53
              · by_cases h_1 : kb < 181
                · have hkb_eq : kb = 117 := by omega
                  subst hkb_eq; exact ev5p_43_117
                · have hkb_eq : kb = 181 := by omega
                  subst hkb_eq; exact ev5p_43_181
        · by_cases h_24 : ka < 49
          · by_cases h_25 : ka < 47
            · have hka_eq : ka = 45 := by omega
              subst hka_eq
              by_cases h_0 : kb < 179
              · have hkb_eq : kb = 115 := by omega
                subst hkb_eq; exact ev5p_45_115
              · have hkb_eq : kb = 179 := by omega
                subst hkb_eq; exact ev5p_45_179
            · have hka_eq : ka = 47 := by omega
              subst hka_eq
              by_cases h_0 : kb < 113
              · have hkb_eq : kb = 49 := by omega
                subst hkb_eq; exact ev5p_47_49
              · by_cases h_1 : kb < 177
                · have hkb_eq : kb = 113 := by omega
                  subst hkb_eq; exact ev5p_47_113
                · have hkb_eq : kb = 177 := by omega
                  subst hkb_eq; exact ev5p_47_177
          · by_cases h_26 : ka < 51
            · have hka_eq : ka = 49 := by omega
              subst hka_eq
              by_cases h_0 : kb < 175
              · have hkb_eq : kb = 111 := by omega
                subst hkb_eq; exact ev5p_49_111
              · have hkb_eq : kb = 175 := by omega
                subst hkb_eq; exact ev5p_49_175
            · by_cases h_27 : ka < 53
              · have hka_eq : ka = 51 := by omega
                subst hka_eq
                by_cases h_0 : kb < 173
                · have hkb_eq : kb = 109 := by omega
                  subst hkb_eq; exact ev5p_51_109
                · have hkb_eq : kb = 173 := by omega
                  subst hkb_eq; exact ev5p_51_173
              · have hka_eq : ka = 53 := by omega
                subst hka_eq
                by_cases h_0 : kb < 171
                · have hkb_eq : kb = 107 := by omega
                  subst hkb_eq; exact ev5p_53_107
                · have hkb_eq : kb = 171 := by omega
                  subst hkb_eq; exact ev5p_53_171
      · by_cases h_28 : ka < 65
        · by_cases h_29 : ka < 59
          · by_cases h_30 : ka < 57
            · have hka_eq : ka = 55 := by omega
              subst hka_eq
              by_cases h_0 : kb < 169
              · have hkb_eq : kb = 105 := by omega
                subst hkb_eq; exact ev5p_55_105
              · have hkb_eq : kb = 169 := by omega
                subst hkb_eq; exact ev5p_55_169
            · have hka_eq : ka = 57 := by omega
              subst hka_eq
              by_cases h_0 : kb < 167
              · have hkb_eq : kb = 103 := by omega
                subst hkb_eq; exact ev5p_57_103
              · have hkb_eq : kb = 167 := by omega
                subst hkb_eq; exact ev5p_57_167
          · by_cases h_31 : ka < 61
            · have hka_eq : ka = 59 := by omega
              subst hka_eq
              by_cases h_0 : kb < 165
              · have hkb_eq : kb = 101 := by omega
                subst hkb_eq; exact ev5p_59_101
              · have hkb_eq : kb = 165 := by omega
                subst hkb_eq; exact ev5p_59_165
            · by_cases h_32 : ka < 63
              · have hka_eq : ka = 61 := by omega
                subst hka_eq
                by_cases h_0 : kb < 163
                · have hkb_eq : kb = 99 := by omega
                  subst hkb_eq; exact ev5p_61_99
                · have hkb_eq : kb = 163 := by omega
                  subst hkb_eq; exact ev5p_61_163
              · have hka_eq : ka = 63 := by omega
                subst hka_eq
                by_cases h_0 : kb < 161
                · have hkb_eq : kb = 97 := by omega
                  subst hkb_eq; exact ev5p_63_97
                · have hkb_eq : kb = 161 := by omega
                  subst hkb_eq; exact ev5p_63_161
        · by_cases h_33 : ka < 69
          · by_cases h_34 : ka < 67
            · have hka_eq : ka = 65 := by omega
              subst hka_eq
              by_cases h_0 : kb < 159
              · have hkb_eq : kb = 95 := by omega
                subst hkb_eq; exact ev5p_65_95
              · have hkb_eq : kb = 159 := by omega
                subst hkb_eq; exact ev5p_65_159
            · have hka_eq : ka = 67 := by omega
              subst hka_eq
              by_cases h_0 : kb < 157
              · have hkb_eq : kb = 93 := by omega
                subst hkb_eq; exact ev5p_67_93
              · have hkb_eq : kb = 157 := by omega
                subst hkb_eq; exact ev5p_67_157
          · by_cases h_35 : ka < 71
            · have hka_eq : ka = 69 := by omega
              subst hka_eq
              by_cases h_0 : kb < 155
              · have hkb_eq : kb = 91 := by omega
                subst hkb_eq; exact ev5p_69_91
              · have hkb_eq : kb = 155 := by omega
                subst hkb_eq; exact ev5p_69_155
            · by_cases h_36 : ka < 73
              · have hka_eq : ka = 71 := by omega
                subst hka_eq
                by_cases h_0 : kb < 153
                · have hkb_eq : kb = 89 := by omega
                  subst hkb_eq; exact ev5p_71_89
                · have hkb_eq : kb = 153 := by omega
                  subst hkb_eq; exact ev5p_71_153
              · have hka_eq : ka = 73 := by omega
                subst hka_eq
                by_cases h_0 : kb < 151
                · have hkb_eq : kb = 87 := by omega
                  subst hkb_eq; exact ev5p_73_87
                · have hkb_eq : kb = 151 := by omega
                  subst hkb_eq; exact ev5p_73_151
  · by_cases h_37 : ka < 113
    · by_cases h_38 : ka < 93
      · by_cases h_39 : ka < 83
        · by_cases h_40 : ka < 79
          · by_cases h_41 : ka < 77
            · have hka_eq : ka = 75 := by omega
              subst hka_eq
              by_cases h_0 : kb < 149
              · have hkb_eq : kb = 85 := by omega
                subst hkb_eq; exact ev5p_75_85
              · have hkb_eq : kb = 149 := by omega
                subst hkb_eq; exact ev5p_75_149
            · have hka_eq : ka = 77 := by omega
              subst hka_eq
              by_cases h_0 : kb < 147
              · have hkb_eq : kb = 83 := by omega
                subst hkb_eq; exact ev5p_77_83
              · have hkb_eq : kb = 147 := by omega
                subst hkb_eq; exact ev5p_77_147
          · by_cases h_42 : ka < 81
            · have hka_eq : ka = 79 := by omega
              subst hka_eq
              by_cases h_0 : kb < 145
              · have hkb_eq : kb = 81 := by omega
                subst hkb_eq; exact ev5p_79_81
              · have hkb_eq : kb = 145 := by omega
                subst hkb_eq; exact ev5p_79_145
            · have hka_eq : ka = 81 := by omega
              subst hka_eq
              have hkb_eq : kb = 143 := by omega
              subst hkb_eq; exact ev5p_81_143
        · by_cases h_43 : ka < 87
          · by_cases h_44 : ka < 85
            · have hka_eq : ka = 83 := by omega
              subst hka_eq
              have hkb_eq : kb = 141 := by omega
              subst hkb_eq; exact ev5p_83_141
            · have hka_eq : ka = 85 := by omega
              subst hka_eq
              have hkb_eq : kb = 139 := by omega
              subst hkb_eq; exact ev5p_85_139
          · by_cases h_45 : ka < 89
            · have hka_eq : ka = 87 := by omega
              subst hka_eq
              have hkb_eq : kb = 137 := by omega
              subst hkb_eq; exact ev5p_87_137
            · by_cases h_46 : ka < 91
              · have hka_eq : ka = 89 := by omega
                subst hka_eq
                have hkb_eq : kb = 135 := by omega
                subst hkb_eq; exact ev5p_89_135
              · have hka_eq : ka = 91 := by omega
                subst hka_eq
                have hkb_eq : kb = 133 := by omega
                subst hkb_eq; exact ev5p_91_133
      · by_cases h_47 : ka < 103
        · by_cases h_48 : ka < 97
          · by_cases h_49 : ka < 95
            · have hka_eq : ka = 93 := by omega
              subst hka_eq
              have hkb_eq : kb = 131 := by omega
              subst hkb_eq; exact ev5p_93_131
            · have hka_eq : ka = 95 := by omega
              subst hka_eq
              have hkb_eq : kb = 129 := by omega
              subst hkb_eq; exact ev5p_95_129
          · by_cases h_50 : ka < 99
            · have hka_eq : ka = 97 := by omega
              subst hka_eq
              by_cases h_0 : kb < 191
              · have hkb_eq : kb = 127 := by omega
                subst hkb_eq; exact ev5p_97_127
              · have hkb_eq : kb = 191 := by omega
                subst hkb_eq; exact ev5p_97_191
            · by_cases h_51 : ka < 101
              · have hka_eq : ka = 99 := by omega
                subst hka_eq
                have hkb_eq : kb = 125 := by omega
                subst hkb_eq; exact ev5p_99_125
              · have hka_eq : ka = 101 := by omega
                subst hka_eq
                by_cases h_0 : kb < 187
                · have hkb_eq : kb = 123 := by omega
                  subst hkb_eq; exact ev5p_101_123
                · have hkb_eq : kb = 187 := by omega
                  subst hkb_eq; exact ev5p_101_187
        · by_cases h_52 : ka < 107
          · by_cases h_53 : ka < 105
            · have hka_eq : ka = 103 := by omega
              subst hka_eq
              by_cases h_0 : kb < 185
              · have hkb_eq : kb = 121 := by omega
                subst hkb_eq; exact ev5p_103_121
              · have hkb_eq : kb = 185 := by omega
                subst hkb_eq; exact ev5p_103_185
            · have hka_eq : ka = 105 := by omega
              subst hka_eq
              have hkb_eq : kb = 119 := by omega
              subst hkb_eq; exact ev5p_105_119
          · by_cases h_54 : ka < 109
            · have hka_eq : ka = 107 := by omega
              subst hka_eq
              by_cases h_0 : kb < 181
              · have hkb_eq : kb = 117 := by omega
                subst hkb_eq; exact ev5p_107_117
              · have hkb_eq : kb = 181 := by omega
                subst hkb_eq; exact ev5p_107_181
            · by_cases h_55 : ka < 111
              · have hka_eq : ka = 109 := by omega
                subst hka_eq
                by_cases h_0 : kb < 179
                · have hkb_eq : kb = 115 := by omega
                  subst hkb_eq; exact ev5p_109_115
                · have hkb_eq : kb = 179 := by omega
                  subst hkb_eq; exact ev5p_109_179
              · have hka_eq : ka = 111 := by omega
                subst hka_eq
                have hkb_eq : kb = 113 := by omega
                subst hkb_eq; exact ev5p_111_113
    · by_cases h_56 : ka < 139
      · by_cases h_57 : ka < 125
        · by_cases h_58 : ka < 119
          · by_cases h_59 : ka < 115
            · have hka_eq : ka = 113 := by omega
              subst hka_eq
              have hkb_eq : kb = 175 := by omega
              subst hkb_eq; exact ev5p_113_175
            · have hka_eq : ka = 115 := by omega
              subst hka_eq
              have hkb_eq : kb = 173 := by omega
              subst hkb_eq; exact ev5p_115_173
          · by_cases h_60 : ka < 121
            · have hka_eq : ka = 119 := by omega
              subst hka_eq
              have hkb_eq : kb = 169 := by omega
              subst hkb_eq; exact ev5p_119_169
            · have hka_eq : ka = 121 := by omega
              subst hka_eq
              have hkb_eq : kb = 167 := by omega
              subst hkb_eq; exact ev5p_121_167
        · by_cases h_61 : ka < 131
          · by_cases h_62 : ka < 127
            · have hka_eq : ka = 125 := by omega
              subst hka_eq
              have hkb_eq : kb = 163 := by omega
              subst hkb_eq; exact ev5p_125_163
            · have hka_eq : ka = 127 := by omega
              subst hka_eq
              have hkb_eq : kb = 161 := by omega
              subst hkb_eq; exact ev5p_127_161
          · by_cases h_63 : ka < 133
            · have hka_eq : ka = 131 := by omega
              subst hka_eq
              have hkb_eq : kb = 157 := by omega
              subst hkb_eq; exact ev5p_131_157
            · by_cases h_64 : ka < 137
              · have hka_eq : ka = 133 := by omega
                subst hka_eq
                have hkb_eq : kb = 155 := by omega
                subst hkb_eq; exact ev5p_133_155
              · have hka_eq : ka = 137 := by omega
                subst hka_eq
                have hkb_eq : kb = 151 := by omega
                subst hkb_eq; exact ev5p_137_151
      · by_cases h_65 : ka < 167
        · by_cases h_66 : ka < 161
          · by_cases h_67 : ka < 143
            · have hka_eq : ka = 139 := by omega
              subst hka_eq
              have hkb_eq : kb = 149 := by omega
              subst hkb_eq; exact ev5p_139_149
            · have hka_eq : ka = 143 := by omega
              subst hka_eq
              have hkb_eq : kb = 145 := by omega
              subst hkb_eq; exact ev5p_143_145
          · by_cases h_68 : ka < 163
            · have hka_eq : ka = 161 := by omega
              subst hka_eq
              have hkb_eq : kb = 191 := by omega
              subst hkb_eq; exact ev5p_161_191
            · by_cases h_69 : ka < 165
              · have hka_eq : ka = 163 := by omega
                subst hka_eq
                have hkb_eq : kb = 189 := by omega
                subst hkb_eq; exact ev5p_163_189
              · have hka_eq : ka = 165 := by omega
                subst hka_eq
                have hkb_eq : kb = 187 := by omega
                subst hkb_eq; exact ev5p_165_187
        · by_cases h_70 : ka < 171
          · by_cases h_71 : ka < 169
            · have hka_eq : ka = 167 := by omega
              subst hka_eq
              have hkb_eq : kb = 185 := by omega
              subst hkb_eq; exact ev5p_167_185
            · have hka_eq : ka = 169 := by omega
              subst hka_eq
              have hkb_eq : kb = 183 := by omega
              subst hkb_eq; exact ev5p_169_183
          · by_cases h_72 : ka < 173
            · have hka_eq : ka = 171 := by omega
              subst hka_eq
              have hkb_eq : kb = 181 := by omega
              subst hkb_eq; exact ev5p_171_181
            · by_cases h_73 : ka < 175
              · have hka_eq : ka = 173 := by omega
                subst hka_eq
                have hkb_eq : kb = 179 := by omega
                subst hkb_eq; exact ev5p_173_179
              · have hka_eq : ka = 175 := by omega
                subst hka_eq
                have hkb_eq : kb = 177 := by omega
                subst hkb_eq; exact ev5p_175_177

theorem ev5_no_coprime_sum (a b c : Nat)
    (ha : ProductRep a) (hb : ProductRep b)
    (hm : ProductRep (c / 32))
    (hlo : 1125899906842624 ≤ c) (hhi : c < 144115188075855872)
    (hdiv : c % 32 = 0) (hndiv : c % 64 ≠ 0)
    (hg : a.gcd b = 1) : a + b ≠ c := by
  intro he
  exact even_v2_no_sum_of_div (shift := 32) (by decide) (by decide) hdiv hndiv hg he
    fun m hm_eq hao hbo hmo =>
      even_v2_no_coprime_sum (shift := 32) (MOD := 192) (mLo := 35184372088832) (mHi := 4503599627370496) (HI := 144115188075855872)
        (by decide) (by decide) (by decide) ev5O ev5C ev5Cm ev5hCm ev5complete ev5hPairs
        ha hb (hm_eq ▸ hm) hao hbo hmo (by omega) (by omega) (by omega) (by omega) hg
end JSP000780.Finite
