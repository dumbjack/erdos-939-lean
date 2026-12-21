module
public import Erdos939.Ev6EvOK
public import Erdos939.Ev6Cov
public import Erdos939.Ev6SB0
public import Erdos939.Ev6SB1
public import Erdos939.Ev6SB10
public import Erdos939.Ev6SB11
public import Erdos939.Ev6SB12
public import Erdos939.Ev6SB13
public import Erdos939.Ev6SB14
public import Erdos939.Ev6SB15
public import Erdos939.Ev6SB16
public import Erdos939.Ev6SB17
public import Erdos939.Ev6SB18
public import Erdos939.Ev6SB19
public import Erdos939.Ev6SB2
public import Erdos939.Ev6SB20
public import Erdos939.Ev6SB21
public import Erdos939.Ev6SB22
public import Erdos939.Ev6SB23
public import Erdos939.Ev6SB24
public import Erdos939.Ev6SB25
public import Erdos939.Ev6SB26
public import Erdos939.Ev6SB27
public import Erdos939.Ev6SB28
public import Erdos939.Ev6SB29
public import Erdos939.Ev6SB3
public import Erdos939.Ev6SB30
public import Erdos939.Ev6SB31
public import Erdos939.Ev6SB32
public import Erdos939.Ev6SB4
public import Erdos939.Ev6SB5
public import Erdos939.Ev6SB6
public import Erdos939.Ev6SB7
public import Erdos939.Ev6SB8
public import Erdos939.Ev6SB9

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev6hPairs : ∀ ka kb, ka < 384 → kb < 384 → ka % 2 = 1 → kb % 2 = 1 →
    (ka + kb) % 128 = 64 → ¬ (ka % 3 = 0 ∧ kb % 3 = 0) → ka < kb →
    sumPairsOK (ev6Cm ((ka + kb) % 3)) (ev6O ka).values (ev6O kb).values := by
  intro ka kb hka hkb hoa hob hsm hn3 hlt
  by_cases h_0 : ka < 149
  · by_cases h_1 : ka < 75
    · by_cases h_2 : ka < 37
      · by_cases h_3 : ka < 19
        · by_cases h_4 : ka < 9
          · by_cases h_5 : ka < 5
            · by_cases h_6 : ka < 3
              · have hka_eq : ka = 1 := by omega
                subst hka_eq
                by_cases h_0 : kb < 191
                · have hkb_eq : kb = 63 := by omega
                  subst hkb_eq; exact ev6p_1_63
                · by_cases h_1 : kb < 319
                  · have hkb_eq : kb = 191 := by omega
                    subst hkb_eq; exact ev6p_1_191
                  · have hkb_eq : kb = 319 := by omega
                    subst hkb_eq; exact ev6p_1_319
              · have hka_eq : ka = 3 := by omega
                subst hka_eq
                by_cases h_0 : kb < 317
                · have hkb_eq : kb = 61 := by omega
                  subst hkb_eq; exact ev6p_3_61
                · have hkb_eq : kb = 317 := by omega
                  subst hkb_eq; exact ev6p_3_317
            · by_cases h_7 : ka < 7
              · have hka_eq : ka = 5 := by omega
                subst hka_eq
                by_cases h_0 : kb < 187
                · have hkb_eq : kb = 59 := by omega
                  subst hkb_eq; exact ev6p_5_59
                · by_cases h_1 : kb < 315
                  · have hkb_eq : kb = 187 := by omega
                    subst hkb_eq; exact ev6p_5_187
                  · have hkb_eq : kb = 315 := by omega
                    subst hkb_eq; exact ev6p_5_315
              · have hka_eq : ka = 7 := by omega
                subst hka_eq
                by_cases h_0 : kb < 185
                · have hkb_eq : kb = 57 := by omega
                  subst hkb_eq; exact ev6p_7_57
                · by_cases h_1 : kb < 313
                  · have hkb_eq : kb = 185 := by omega
                    subst hkb_eq; exact ev6p_7_185
                  · have hkb_eq : kb = 313 := by omega
                    subst hkb_eq; exact ev6p_7_313
          · by_cases h_8 : ka < 13
            · by_cases h_9 : ka < 11
              · have hka_eq : ka = 9 := by omega
                subst hka_eq
                by_cases h_0 : kb < 311
                · have hkb_eq : kb = 55 := by omega
                  subst hkb_eq; exact ev6p_9_55
                · have hkb_eq : kb = 311 := by omega
                  subst hkb_eq; exact ev6p_9_311
              · have hka_eq : ka = 11 := by omega
                subst hka_eq
                by_cases h_0 : kb < 181
                · have hkb_eq : kb = 53 := by omega
                  subst hkb_eq; exact ev6p_11_53
                · by_cases h_1 : kb < 309
                  · have hkb_eq : kb = 181 := by omega
                    subst hkb_eq; exact ev6p_11_181
                  · have hkb_eq : kb = 309 := by omega
                    subst hkb_eq; exact ev6p_11_309
            · by_cases h_10 : ka < 15
              · have hka_eq : ka = 13 := by omega
                subst hka_eq
                by_cases h_0 : kb < 179
                · have hkb_eq : kb = 51 := by omega
                  subst hkb_eq; exact ev6p_13_51
                · by_cases h_1 : kb < 307
                  · have hkb_eq : kb = 179 := by omega
                    subst hkb_eq; exact ev6p_13_179
                  · have hkb_eq : kb = 307 := by omega
                    subst hkb_eq; exact ev6p_13_307
              · by_cases h_11 : ka < 17
                · have hka_eq : ka = 15 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 305
                  · have hkb_eq : kb = 49 := by omega
                    subst hkb_eq; exact ev6p_15_49
                  · have hkb_eq : kb = 305 := by omega
                    subst hkb_eq; exact ev6p_15_305
                · have hka_eq : ka = 17 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 175
                  · have hkb_eq : kb = 47 := by omega
                    subst hkb_eq; exact ev6p_17_47
                  · by_cases h_1 : kb < 303
                    · have hkb_eq : kb = 175 := by omega
                      subst hkb_eq; exact ev6p_17_175
                    · have hkb_eq : kb = 303 := by omega
                      subst hkb_eq; exact ev6p_17_303
        · by_cases h_12 : ka < 27
          · by_cases h_13 : ka < 23
            · by_cases h_14 : ka < 21
              · have hka_eq : ka = 19 := by omega
                subst hka_eq
                by_cases h_0 : kb < 173
                · have hkb_eq : kb = 45 := by omega
                  subst hkb_eq; exact ev6p_19_45
                · by_cases h_1 : kb < 301
                  · have hkb_eq : kb = 173 := by omega
                    subst hkb_eq; exact ev6p_19_173
                  · have hkb_eq : kb = 301 := by omega
                    subst hkb_eq; exact ev6p_19_301
              · have hka_eq : ka = 21 := by omega
                subst hka_eq
                by_cases h_0 : kb < 299
                · have hkb_eq : kb = 43 := by omega
                  subst hkb_eq; exact ev6p_21_43
                · have hkb_eq : kb = 299 := by omega
                  subst hkb_eq; exact ev6p_21_299
            · by_cases h_15 : ka < 25
              · have hka_eq : ka = 23 := by omega
                subst hka_eq
                by_cases h_0 : kb < 169
                · have hkb_eq : kb = 41 := by omega
                  subst hkb_eq; exact ev6p_23_41
                · by_cases h_1 : kb < 297
                  · have hkb_eq : kb = 169 := by omega
                    subst hkb_eq; exact ev6p_23_169
                  · have hkb_eq : kb = 297 := by omega
                    subst hkb_eq; exact ev6p_23_297
              · have hka_eq : ka = 25 := by omega
                subst hka_eq
                by_cases h_0 : kb < 167
                · have hkb_eq : kb = 39 := by omega
                  subst hkb_eq; exact ev6p_25_39
                · by_cases h_1 : kb < 295
                  · have hkb_eq : kb = 167 := by omega
                    subst hkb_eq; exact ev6p_25_167
                  · have hkb_eq : kb = 295 := by omega
                    subst hkb_eq; exact ev6p_25_295
          · by_cases h_16 : ka < 31
            · by_cases h_17 : ka < 29
              · have hka_eq : ka = 27 := by omega
                subst hka_eq
                by_cases h_0 : kb < 293
                · have hkb_eq : kb = 37 := by omega
                  subst hkb_eq; exact ev6p_27_37
                · have hkb_eq : kb = 293 := by omega
                  subst hkb_eq; exact ev6p_27_293
              · have hka_eq : ka = 29 := by omega
                subst hka_eq
                by_cases h_0 : kb < 163
                · have hkb_eq : kb = 35 := by omega
                  subst hkb_eq; exact ev6p_29_35
                · by_cases h_1 : kb < 291
                  · have hkb_eq : kb = 163 := by omega
                    subst hkb_eq; exact ev6p_29_163
                  · have hkb_eq : kb = 291 := by omega
                    subst hkb_eq; exact ev6p_29_291
            · by_cases h_18 : ka < 33
              · have hka_eq : ka = 31 := by omega
                subst hka_eq
                by_cases h_0 : kb < 161
                · have hkb_eq : kb = 33 := by omega
                  subst hkb_eq; exact ev6p_31_33
                · by_cases h_1 : kb < 289
                  · have hkb_eq : kb = 161 := by omega
                    subst hkb_eq; exact ev6p_31_161
                  · have hkb_eq : kb = 289 := by omega
                    subst hkb_eq; exact ev6p_31_289
              · by_cases h_19 : ka < 35
                · have hka_eq : ka = 33 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 287 := by omega
                  subst hkb_eq; exact ev6p_33_287
                · have hka_eq : ka = 35 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 285
                  · have hkb_eq : kb = 157 := by omega
                    subst hkb_eq; exact ev6p_35_157
                  · have hkb_eq : kb = 285 := by omega
                    subst hkb_eq; exact ev6p_35_285
      · by_cases h_20 : ka < 55
        · by_cases h_21 : ka < 45
          · by_cases h_22 : ka < 41
            · by_cases h_23 : ka < 39
              · have hka_eq : ka = 37 := by omega
                subst hka_eq
                by_cases h_0 : kb < 283
                · have hkb_eq : kb = 155 := by omega
                  subst hkb_eq; exact ev6p_37_155
                · have hkb_eq : kb = 283 := by omega
                  subst hkb_eq; exact ev6p_37_283
              · have hka_eq : ka = 39 := by omega
                subst hka_eq
                have hkb_eq : kb = 281 := by omega
                subst hkb_eq; exact ev6p_39_281
            · by_cases h_24 : ka < 43
              · have hka_eq : ka = 41 := by omega
                subst hka_eq
                by_cases h_0 : kb < 279
                · have hkb_eq : kb = 151 := by omega
                  subst hkb_eq; exact ev6p_41_151
                · have hkb_eq : kb = 279 := by omega
                  subst hkb_eq; exact ev6p_41_279
              · have hka_eq : ka = 43 := by omega
                subst hka_eq
                by_cases h_0 : kb < 277
                · have hkb_eq : kb = 149 := by omega
                  subst hkb_eq; exact ev6p_43_149
                · have hkb_eq : kb = 277 := by omega
                  subst hkb_eq; exact ev6p_43_277
          · by_cases h_25 : ka < 49
            · by_cases h_26 : ka < 47
              · have hka_eq : ka = 45 := by omega
                subst hka_eq
                have hkb_eq : kb = 275 := by omega
                subst hkb_eq; exact ev6p_45_275
              · have hka_eq : ka = 47 := by omega
                subst hka_eq
                by_cases h_0 : kb < 273
                · have hkb_eq : kb = 145 := by omega
                  subst hkb_eq; exact ev6p_47_145
                · have hkb_eq : kb = 273 := by omega
                  subst hkb_eq; exact ev6p_47_273
            · by_cases h_27 : ka < 51
              · have hka_eq : ka = 49 := by omega
                subst hka_eq
                by_cases h_0 : kb < 271
                · have hkb_eq : kb = 143 := by omega
                  subst hkb_eq; exact ev6p_49_143
                · have hkb_eq : kb = 271 := by omega
                  subst hkb_eq; exact ev6p_49_271
              · by_cases h_28 : ka < 53
                · have hka_eq : ka = 51 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 269 := by omega
                  subst hkb_eq; exact ev6p_51_269
                · have hka_eq : ka = 53 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 267
                  · have hkb_eq : kb = 139 := by omega
                    subst hkb_eq; exact ev6p_53_139
                  · have hkb_eq : kb = 267 := by omega
                    subst hkb_eq; exact ev6p_53_267
        · by_cases h_29 : ka < 65
          · by_cases h_30 : ka < 59
            · by_cases h_31 : ka < 57
              · have hka_eq : ka = 55 := by omega
                subst hka_eq
                by_cases h_0 : kb < 265
                · have hkb_eq : kb = 137 := by omega
                  subst hkb_eq; exact ev6p_55_137
                · have hkb_eq : kb = 265 := by omega
                  subst hkb_eq; exact ev6p_55_265
              · have hka_eq : ka = 57 := by omega
                subst hka_eq
                have hkb_eq : kb = 263 := by omega
                subst hkb_eq; exact ev6p_57_263
            · by_cases h_32 : ka < 61
              · have hka_eq : ka = 59 := by omega
                subst hka_eq
                by_cases h_0 : kb < 261
                · have hkb_eq : kb = 133 := by omega
                  subst hkb_eq; exact ev6p_59_133
                · have hkb_eq : kb = 261 := by omega
                  subst hkb_eq; exact ev6p_59_261
              · by_cases h_33 : ka < 63
                · have hka_eq : ka = 61 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 259
                  · have hkb_eq : kb = 131 := by omega
                    subst hkb_eq; exact ev6p_61_131
                  · have hkb_eq : kb = 259 := by omega
                    subst hkb_eq; exact ev6p_61_259
                · have hka_eq : ka = 63 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 257 := by omega
                  subst hkb_eq; exact ev6p_63_257
          · by_cases h_34 : ka < 69
            · by_cases h_35 : ka < 67
              · have hka_eq : ka = 65 := by omega
                subst hka_eq
                by_cases h_0 : kb < 255
                · have hkb_eq : kb = 127 := by omega
                  subst hkb_eq; exact ev6p_65_127
                · by_cases h_1 : kb < 383
                  · have hkb_eq : kb = 255 := by omega
                    subst hkb_eq; exact ev6p_65_255
                  · have hkb_eq : kb = 383 := by omega
                    subst hkb_eq; exact ev6p_65_383
              · have hka_eq : ka = 67 := by omega
                subst hka_eq
                by_cases h_0 : kb < 253
                · have hkb_eq : kb = 125 := by omega
                  subst hkb_eq; exact ev6p_67_125
                · by_cases h_1 : kb < 381
                  · have hkb_eq : kb = 253 := by omega
                    subst hkb_eq; exact ev6p_67_253
                  · have hkb_eq : kb = 381 := by omega
                    subst hkb_eq; exact ev6p_67_381
            · by_cases h_36 : ka < 71
              · have hka_eq : ka = 69 := by omega
                subst hka_eq
                by_cases h_0 : kb < 379
                · have hkb_eq : kb = 251 := by omega
                  subst hkb_eq; exact ev6p_69_251
                · have hkb_eq : kb = 379 := by omega
                  subst hkb_eq; exact ev6p_69_379
              · by_cases h_37 : ka < 73
                · have hka_eq : ka = 71 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 249
                  · have hkb_eq : kb = 121 := by omega
                    subst hkb_eq; exact ev6p_71_121
                  · by_cases h_1 : kb < 377
                    · have hkb_eq : kb = 249 := by omega
                      subst hkb_eq; exact ev6p_71_249
                    · have hkb_eq : kb = 377 := by omega
                      subst hkb_eq; exact ev6p_71_377
                · have hka_eq : ka = 73 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 247
                  · have hkb_eq : kb = 119 := by omega
                    subst hkb_eq; exact ev6p_73_119
                  · by_cases h_1 : kb < 375
                    · have hkb_eq : kb = 247 := by omega
                      subst hkb_eq; exact ev6p_73_247
                    · have hkb_eq : kb = 375 := by omega
                      subst hkb_eq; exact ev6p_73_375
    · by_cases h_38 : ka < 111
      · by_cases h_39 : ka < 93
        · by_cases h_40 : ka < 83
          · by_cases h_41 : ka < 79
            · by_cases h_42 : ka < 77
              · have hka_eq : ka = 75 := by omega
                subst hka_eq
                by_cases h_0 : kb < 373
                · have hkb_eq : kb = 245 := by omega
                  subst hkb_eq; exact ev6p_75_245
                · have hkb_eq : kb = 373 := by omega
                  subst hkb_eq; exact ev6p_75_373
              · have hka_eq : ka = 77 := by omega
                subst hka_eq
                by_cases h_0 : kb < 243
                · have hkb_eq : kb = 115 := by omega
                  subst hkb_eq; exact ev6p_77_115
                · by_cases h_1 : kb < 371
                  · have hkb_eq : kb = 243 := by omega
                    subst hkb_eq; exact ev6p_77_243
                  · have hkb_eq : kb = 371 := by omega
                    subst hkb_eq; exact ev6p_77_371
            · by_cases h_43 : ka < 81
              · have hka_eq : ka = 79 := by omega
                subst hka_eq
                by_cases h_0 : kb < 241
                · have hkb_eq : kb = 113 := by omega
                  subst hkb_eq; exact ev6p_79_113
                · by_cases h_1 : kb < 369
                  · have hkb_eq : kb = 241 := by omega
                    subst hkb_eq; exact ev6p_79_241
                  · have hkb_eq : kb = 369 := by omega
                    subst hkb_eq; exact ev6p_79_369
              · have hka_eq : ka = 81 := by omega
                subst hka_eq
                by_cases h_0 : kb < 367
                · have hkb_eq : kb = 239 := by omega
                  subst hkb_eq; exact ev6p_81_239
                · have hkb_eq : kb = 367 := by omega
                  subst hkb_eq; exact ev6p_81_367
          · by_cases h_44 : ka < 87
            · by_cases h_45 : ka < 85
              · have hka_eq : ka = 83 := by omega
                subst hka_eq
                by_cases h_0 : kb < 237
                · have hkb_eq : kb = 109 := by omega
                  subst hkb_eq; exact ev6p_83_109
                · by_cases h_1 : kb < 365
                  · have hkb_eq : kb = 237 := by omega
                    subst hkb_eq; exact ev6p_83_237
                  · have hkb_eq : kb = 365 := by omega
                    subst hkb_eq; exact ev6p_83_365
              · have hka_eq : ka = 85 := by omega
                subst hka_eq
                by_cases h_0 : kb < 235
                · have hkb_eq : kb = 107 := by omega
                  subst hkb_eq; exact ev6p_85_107
                · by_cases h_1 : kb < 363
                  · have hkb_eq : kb = 235 := by omega
                    subst hkb_eq; exact ev6p_85_235
                  · have hkb_eq : kb = 363 := by omega
                    subst hkb_eq; exact ev6p_85_363
            · by_cases h_46 : ka < 89
              · have hka_eq : ka = 87 := by omega
                subst hka_eq
                by_cases h_0 : kb < 361
                · have hkb_eq : kb = 233 := by omega
                  subst hkb_eq; exact ev6p_87_233
                · have hkb_eq : kb = 361 := by omega
                  subst hkb_eq; exact ev6p_87_361
              · by_cases h_47 : ka < 91
                · have hka_eq : ka = 89 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 231
                  · have hkb_eq : kb = 103 := by omega
                    subst hkb_eq; exact ev6p_89_103
                  · by_cases h_1 : kb < 359
                    · have hkb_eq : kb = 231 := by omega
                      subst hkb_eq; exact ev6p_89_231
                    · have hkb_eq : kb = 359 := by omega
                      subst hkb_eq; exact ev6p_89_359
                · have hka_eq : ka = 91 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 229
                  · have hkb_eq : kb = 101 := by omega
                    subst hkb_eq; exact ev6p_91_101
                  · by_cases h_1 : kb < 357
                    · have hkb_eq : kb = 229 := by omega
                      subst hkb_eq; exact ev6p_91_229
                    · have hkb_eq : kb = 357 := by omega
                      subst hkb_eq; exact ev6p_91_357
        · by_cases h_48 : ka < 101
          · by_cases h_49 : ka < 97
            · by_cases h_50 : ka < 95
              · have hka_eq : ka = 93 := by omega
                subst hka_eq
                by_cases h_0 : kb < 355
                · have hkb_eq : kb = 227 := by omega
                  subst hkb_eq; exact ev6p_93_227
                · have hkb_eq : kb = 355 := by omega
                  subst hkb_eq; exact ev6p_93_355
              · have hka_eq : ka = 95 := by omega
                subst hka_eq
                by_cases h_0 : kb < 225
                · have hkb_eq : kb = 97 := by omega
                  subst hkb_eq; exact ev6p_95_97
                · by_cases h_1 : kb < 353
                  · have hkb_eq : kb = 225 := by omega
                    subst hkb_eq; exact ev6p_95_225
                  · have hkb_eq : kb = 353 := by omega
                    subst hkb_eq; exact ev6p_95_353
            · by_cases h_51 : ka < 99
              · have hka_eq : ka = 97 := by omega
                subst hka_eq
                by_cases h_0 : kb < 351
                · have hkb_eq : kb = 223 := by omega
                  subst hkb_eq; exact ev6p_97_223
                · have hkb_eq : kb = 351 := by omega
                  subst hkb_eq; exact ev6p_97_351
              · have hka_eq : ka = 99 := by omega
                subst hka_eq
                by_cases h_0 : kb < 349
                · have hkb_eq : kb = 221 := by omega
                  subst hkb_eq; exact ev6p_99_221
                · have hkb_eq : kb = 349 := by omega
                  subst hkb_eq; exact ev6p_99_349
          · by_cases h_52 : ka < 105
            · by_cases h_53 : ka < 103
              · have hka_eq : ka = 101 := by omega
                subst hka_eq
                by_cases h_0 : kb < 347
                · have hkb_eq : kb = 219 := by omega
                  subst hkb_eq; exact ev6p_101_219
                · have hkb_eq : kb = 347 := by omega
                  subst hkb_eq; exact ev6p_101_347
              · have hka_eq : ka = 103 := by omega
                subst hka_eq
                by_cases h_0 : kb < 345
                · have hkb_eq : kb = 217 := by omega
                  subst hkb_eq; exact ev6p_103_217
                · have hkb_eq : kb = 345 := by omega
                  subst hkb_eq; exact ev6p_103_345
            · by_cases h_54 : ka < 107
              · have hka_eq : ka = 105 := by omega
                subst hka_eq
                by_cases h_0 : kb < 343
                · have hkb_eq : kb = 215 := by omega
                  subst hkb_eq; exact ev6p_105_215
                · have hkb_eq : kb = 343 := by omega
                  subst hkb_eq; exact ev6p_105_343
              · by_cases h_55 : ka < 109
                · have hka_eq : ka = 107 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 341
                  · have hkb_eq : kb = 213 := by omega
                    subst hkb_eq; exact ev6p_107_213
                  · have hkb_eq : kb = 341 := by omega
                    subst hkb_eq; exact ev6p_107_341
                · have hka_eq : ka = 109 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 339
                  · have hkb_eq : kb = 211 := by omega
                    subst hkb_eq; exact ev6p_109_211
                  · have hkb_eq : kb = 339 := by omega
                    subst hkb_eq; exact ev6p_109_339
      · by_cases h_56 : ka < 129
        · by_cases h_57 : ka < 119
          · by_cases h_58 : ka < 115
            · by_cases h_59 : ka < 113
              · have hka_eq : ka = 111 := by omega
                subst hka_eq
                by_cases h_0 : kb < 337
                · have hkb_eq : kb = 209 := by omega
                  subst hkb_eq; exact ev6p_111_209
                · have hkb_eq : kb = 337 := by omega
                  subst hkb_eq; exact ev6p_111_337
              · have hka_eq : ka = 113 := by omega
                subst hka_eq
                by_cases h_0 : kb < 335
                · have hkb_eq : kb = 207 := by omega
                  subst hkb_eq; exact ev6p_113_207
                · have hkb_eq : kb = 335 := by omega
                  subst hkb_eq; exact ev6p_113_335
            · by_cases h_60 : ka < 117
              · have hka_eq : ka = 115 := by omega
                subst hka_eq
                by_cases h_0 : kb < 333
                · have hkb_eq : kb = 205 := by omega
                  subst hkb_eq; exact ev6p_115_205
                · have hkb_eq : kb = 333 := by omega
                  subst hkb_eq; exact ev6p_115_333
              · have hka_eq : ka = 117 := by omega
                subst hka_eq
                by_cases h_0 : kb < 331
                · have hkb_eq : kb = 203 := by omega
                  subst hkb_eq; exact ev6p_117_203
                · have hkb_eq : kb = 331 := by omega
                  subst hkb_eq; exact ev6p_117_331
          · by_cases h_61 : ka < 123
            · by_cases h_62 : ka < 121
              · have hka_eq : ka = 119 := by omega
                subst hka_eq
                by_cases h_0 : kb < 329
                · have hkb_eq : kb = 201 := by omega
                  subst hkb_eq; exact ev6p_119_201
                · have hkb_eq : kb = 329 := by omega
                  subst hkb_eq; exact ev6p_119_329
              · have hka_eq : ka = 121 := by omega
                subst hka_eq
                by_cases h_0 : kb < 327
                · have hkb_eq : kb = 199 := by omega
                  subst hkb_eq; exact ev6p_121_199
                · have hkb_eq : kb = 327 := by omega
                  subst hkb_eq; exact ev6p_121_327
            · by_cases h_63 : ka < 125
              · have hka_eq : ka = 123 := by omega
                subst hka_eq
                by_cases h_0 : kb < 325
                · have hkb_eq : kb = 197 := by omega
                  subst hkb_eq; exact ev6p_123_197
                · have hkb_eq : kb = 325 := by omega
                  subst hkb_eq; exact ev6p_123_325
              · by_cases h_64 : ka < 127
                · have hka_eq : ka = 125 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 323
                  · have hkb_eq : kb = 195 := by omega
                    subst hkb_eq; exact ev6p_125_195
                  · have hkb_eq : kb = 323 := by omega
                    subst hkb_eq; exact ev6p_125_323
                · have hka_eq : ka = 127 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 321
                  · have hkb_eq : kb = 193 := by omega
                    subst hkb_eq; exact ev6p_127_193
                  · have hkb_eq : kb = 321 := by omega
                    subst hkb_eq; exact ev6p_127_321
        · by_cases h_65 : ka < 139
          · by_cases h_66 : ka < 133
            · by_cases h_67 : ka < 131
              · have hka_eq : ka = 129 := by omega
                subst hka_eq
                by_cases h_0 : kb < 319
                · have hkb_eq : kb = 191 := by omega
                  subst hkb_eq; exact ev6p_129_191
                · have hkb_eq : kb = 319 := by omega
                  subst hkb_eq; exact ev6p_129_319
              · have hka_eq : ka = 131 := by omega
                subst hka_eq
                by_cases h_0 : kb < 317
                · have hkb_eq : kb = 189 := by omega
                  subst hkb_eq; exact ev6p_131_189
                · have hkb_eq : kb = 317 := by omega
                  subst hkb_eq; exact ev6p_131_317
            · by_cases h_68 : ka < 135
              · have hka_eq : ka = 133 := by omega
                subst hka_eq
                by_cases h_0 : kb < 315
                · have hkb_eq : kb = 187 := by omega
                  subst hkb_eq; exact ev6p_133_187
                · have hkb_eq : kb = 315 := by omega
                  subst hkb_eq; exact ev6p_133_315
              · by_cases h_69 : ka < 137
                · have hka_eq : ka = 135 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 313
                  · have hkb_eq : kb = 185 := by omega
                    subst hkb_eq; exact ev6p_135_185
                  · have hkb_eq : kb = 313 := by omega
                    subst hkb_eq; exact ev6p_135_313
                · have hka_eq : ka = 137 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 311
                  · have hkb_eq : kb = 183 := by omega
                    subst hkb_eq; exact ev6p_137_183
                  · have hkb_eq : kb = 311 := by omega
                    subst hkb_eq; exact ev6p_137_311
          · by_cases h_70 : ka < 143
            · by_cases h_71 : ka < 141
              · have hka_eq : ka = 139 := by omega
                subst hka_eq
                by_cases h_0 : kb < 309
                · have hkb_eq : kb = 181 := by omega
                  subst hkb_eq; exact ev6p_139_181
                · have hkb_eq : kb = 309 := by omega
                  subst hkb_eq; exact ev6p_139_309
              · have hka_eq : ka = 141 := by omega
                subst hka_eq
                by_cases h_0 : kb < 307
                · have hkb_eq : kb = 179 := by omega
                  subst hkb_eq; exact ev6p_141_179
                · have hkb_eq : kb = 307 := by omega
                  subst hkb_eq; exact ev6p_141_307
            · by_cases h_72 : ka < 145
              · have hka_eq : ka = 143 := by omega
                subst hka_eq
                by_cases h_0 : kb < 305
                · have hkb_eq : kb = 177 := by omega
                  subst hkb_eq; exact ev6p_143_177
                · have hkb_eq : kb = 305 := by omega
                  subst hkb_eq; exact ev6p_143_305
              · by_cases h_73 : ka < 147
                · have hka_eq : ka = 145 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 303
                  · have hkb_eq : kb = 175 := by omega
                    subst hkb_eq; exact ev6p_145_175
                  · have hkb_eq : kb = 303 := by omega
                    subst hkb_eq; exact ev6p_145_303
                · have hka_eq : ka = 147 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 301
                  · have hkb_eq : kb = 173 := by omega
                    subst hkb_eq; exact ev6p_147_173
                  · have hkb_eq : kb = 301 := by omega
                    subst hkb_eq; exact ev6p_147_301
  · by_cases h_74 : ka < 223
    · by_cases h_75 : ka < 185
      · by_cases h_76 : ka < 167
        · by_cases h_77 : ka < 157
          · by_cases h_78 : ka < 153
            · by_cases h_79 : ka < 151
              · have hka_eq : ka = 149 := by omega
                subst hka_eq
                by_cases h_0 : kb < 299
                · have hkb_eq : kb = 171 := by omega
                  subst hkb_eq; exact ev6p_149_171
                · have hkb_eq : kb = 299 := by omega
                  subst hkb_eq; exact ev6p_149_299
              · have hka_eq : ka = 151 := by omega
                subst hka_eq
                by_cases h_0 : kb < 297
                · have hkb_eq : kb = 169 := by omega
                  subst hkb_eq; exact ev6p_151_169
                · have hkb_eq : kb = 297 := by omega
                  subst hkb_eq; exact ev6p_151_297
            · by_cases h_80 : ka < 155
              · have hka_eq : ka = 153 := by omega
                subst hka_eq
                by_cases h_0 : kb < 295
                · have hkb_eq : kb = 167 := by omega
                  subst hkb_eq; exact ev6p_153_167
                · have hkb_eq : kb = 295 := by omega
                  subst hkb_eq; exact ev6p_153_295
              · have hka_eq : ka = 155 := by omega
                subst hka_eq
                by_cases h_0 : kb < 293
                · have hkb_eq : kb = 165 := by omega
                  subst hkb_eq; exact ev6p_155_165
                · have hkb_eq : kb = 293 := by omega
                  subst hkb_eq; exact ev6p_155_293
          · by_cases h_81 : ka < 161
            · by_cases h_82 : ka < 159
              · have hka_eq : ka = 157 := by omega
                subst hka_eq
                by_cases h_0 : kb < 291
                · have hkb_eq : kb = 163 := by omega
                  subst hkb_eq; exact ev6p_157_163
                · have hkb_eq : kb = 291 := by omega
                  subst hkb_eq; exact ev6p_157_291
              · have hka_eq : ka = 159 := by omega
                subst hka_eq
                by_cases h_0 : kb < 289
                · have hkb_eq : kb = 161 := by omega
                  subst hkb_eq; exact ev6p_159_161
                · have hkb_eq : kb = 289 := by omega
                  subst hkb_eq; exact ev6p_159_289
            · by_cases h_83 : ka < 163
              · have hka_eq : ka = 161 := by omega
                subst hka_eq
                have hkb_eq : kb = 287 := by omega
                subst hkb_eq; exact ev6p_161_287
              · by_cases h_84 : ka < 165
                · have hka_eq : ka = 163 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 285 := by omega
                  subst hkb_eq; exact ev6p_163_285
                · have hka_eq : ka = 165 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 283 := by omega
                  subst hkb_eq; exact ev6p_165_283
        · by_cases h_85 : ka < 175
          · by_cases h_86 : ka < 171
            · by_cases h_87 : ka < 169
              · have hka_eq : ka = 167 := by omega
                subst hka_eq
                have hkb_eq : kb = 281 := by omega
                subst hkb_eq; exact ev6p_167_281
              · have hka_eq : ka = 169 := by omega
                subst hka_eq
                have hkb_eq : kb = 279 := by omega
                subst hkb_eq; exact ev6p_169_279
            · by_cases h_88 : ka < 173
              · have hka_eq : ka = 171 := by omega
                subst hka_eq
                have hkb_eq : kb = 277 := by omega
                subst hkb_eq; exact ev6p_171_277
              · have hka_eq : ka = 173 := by omega
                subst hka_eq
                have hkb_eq : kb = 275 := by omega
                subst hkb_eq; exact ev6p_173_275
          · by_cases h_89 : ka < 179
            · by_cases h_90 : ka < 177
              · have hka_eq : ka = 175 := by omega
                subst hka_eq
                have hkb_eq : kb = 273 := by omega
                subst hkb_eq; exact ev6p_175_273
              · have hka_eq : ka = 177 := by omega
                subst hka_eq
                have hkb_eq : kb = 271 := by omega
                subst hkb_eq; exact ev6p_177_271
            · by_cases h_91 : ka < 181
              · have hka_eq : ka = 179 := by omega
                subst hka_eq
                have hkb_eq : kb = 269 := by omega
                subst hkb_eq; exact ev6p_179_269
              · by_cases h_92 : ka < 183
                · have hka_eq : ka = 181 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 267 := by omega
                  subst hkb_eq; exact ev6p_181_267
                · have hka_eq : ka = 183 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 265 := by omega
                  subst hkb_eq; exact ev6p_183_265
      · by_cases h_93 : ka < 203
        · by_cases h_94 : ka < 193
          · by_cases h_95 : ka < 189
            · by_cases h_96 : ka < 187
              · have hka_eq : ka = 185 := by omega
                subst hka_eq
                have hkb_eq : kb = 263 := by omega
                subst hkb_eq; exact ev6p_185_263
              · have hka_eq : ka = 187 := by omega
                subst hka_eq
                have hkb_eq : kb = 261 := by omega
                subst hkb_eq; exact ev6p_187_261
            · by_cases h_97 : ka < 191
              · have hka_eq : ka = 189 := by omega
                subst hka_eq
                have hkb_eq : kb = 259 := by omega
                subst hkb_eq; exact ev6p_189_259
              · have hka_eq : ka = 191 := by omega
                subst hka_eq
                have hkb_eq : kb = 257 := by omega
                subst hkb_eq; exact ev6p_191_257
          · by_cases h_98 : ka < 197
            · by_cases h_99 : ka < 195
              · have hka_eq : ka = 193 := by omega
                subst hka_eq
                by_cases h_0 : kb < 383
                · have hkb_eq : kb = 255 := by omega
                  subst hkb_eq; exact ev6p_193_255
                · have hkb_eq : kb = 383 := by omega
                  subst hkb_eq; exact ev6p_193_383
              · have hka_eq : ka = 195 := by omega
                subst hka_eq
                have hkb_eq : kb = 253 := by omega
                subst hkb_eq; exact ev6p_195_253
            · by_cases h_100 : ka < 199
              · have hka_eq : ka = 197 := by omega
                subst hka_eq
                by_cases h_0 : kb < 379
                · have hkb_eq : kb = 251 := by omega
                  subst hkb_eq; exact ev6p_197_251
                · have hkb_eq : kb = 379 := by omega
                  subst hkb_eq; exact ev6p_197_379
              · by_cases h_101 : ka < 201
                · have hka_eq : ka = 199 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 377
                  · have hkb_eq : kb = 249 := by omega
                    subst hkb_eq; exact ev6p_199_249
                  · have hkb_eq : kb = 377 := by omega
                    subst hkb_eq; exact ev6p_199_377
                · have hka_eq : ka = 201 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 247 := by omega
                  subst hkb_eq; exact ev6p_201_247
        · by_cases h_102 : ka < 213
          · by_cases h_103 : ka < 207
            · by_cases h_104 : ka < 205
              · have hka_eq : ka = 203 := by omega
                subst hka_eq
                by_cases h_0 : kb < 373
                · have hkb_eq : kb = 245 := by omega
                  subst hkb_eq; exact ev6p_203_245
                · have hkb_eq : kb = 373 := by omega
                  subst hkb_eq; exact ev6p_203_373
              · have hka_eq : ka = 205 := by omega
                subst hka_eq
                by_cases h_0 : kb < 371
                · have hkb_eq : kb = 243 := by omega
                  subst hkb_eq; exact ev6p_205_243
                · have hkb_eq : kb = 371 := by omega
                  subst hkb_eq; exact ev6p_205_371
            · by_cases h_105 : ka < 209
              · have hka_eq : ka = 207 := by omega
                subst hka_eq
                have hkb_eq : kb = 241 := by omega
                subst hkb_eq; exact ev6p_207_241
              · by_cases h_106 : ka < 211
                · have hka_eq : ka = 209 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 367
                  · have hkb_eq : kb = 239 := by omega
                    subst hkb_eq; exact ev6p_209_239
                  · have hkb_eq : kb = 367 := by omega
                    subst hkb_eq; exact ev6p_209_367
                · have hka_eq : ka = 211 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 365
                  · have hkb_eq : kb = 237 := by omega
                    subst hkb_eq; exact ev6p_211_237
                  · have hkb_eq : kb = 365 := by omega
                    subst hkb_eq; exact ev6p_211_365
          · by_cases h_107 : ka < 217
            · by_cases h_108 : ka < 215
              · have hka_eq : ka = 213 := by omega
                subst hka_eq
                have hkb_eq : kb = 235 := by omega
                subst hkb_eq; exact ev6p_213_235
              · have hka_eq : ka = 215 := by omega
                subst hka_eq
                by_cases h_0 : kb < 361
                · have hkb_eq : kb = 233 := by omega
                  subst hkb_eq; exact ev6p_215_233
                · have hkb_eq : kb = 361 := by omega
                  subst hkb_eq; exact ev6p_215_361
            · by_cases h_109 : ka < 219
              · have hka_eq : ka = 217 := by omega
                subst hka_eq
                by_cases h_0 : kb < 359
                · have hkb_eq : kb = 231 := by omega
                  subst hkb_eq; exact ev6p_217_231
                · have hkb_eq : kb = 359 := by omega
                  subst hkb_eq; exact ev6p_217_359
              · by_cases h_110 : ka < 221
                · have hka_eq : ka = 219 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 229 := by omega
                  subst hkb_eq; exact ev6p_219_229
                · have hka_eq : ka = 221 := by omega
                  subst hka_eq
                  by_cases h_0 : kb < 355
                  · have hkb_eq : kb = 227 := by omega
                    subst hkb_eq; exact ev6p_221_227
                  · have hkb_eq : kb = 355 := by omega
                    subst hkb_eq; exact ev6p_221_355
    · by_cases h_111 : ka < 281
      · by_cases h_112 : ka < 251
        · by_cases h_113 : ka < 235
          · by_cases h_114 : ka < 229
            · by_cases h_115 : ka < 227
              · have hka_eq : ka = 223 := by omega
                subst hka_eq
                by_cases h_0 : kb < 353
                · have hkb_eq : kb = 225 := by omega
                  subst hkb_eq; exact ev6p_223_225
                · have hkb_eq : kb = 353 := by omega
                  subst hkb_eq; exact ev6p_223_353
              · have hka_eq : ka = 227 := by omega
                subst hka_eq
                have hkb_eq : kb = 349 := by omega
                subst hkb_eq; exact ev6p_227_349
            · by_cases h_116 : ka < 233
              · have hka_eq : ka = 229 := by omega
                subst hka_eq
                have hkb_eq : kb = 347 := by omega
                subst hkb_eq; exact ev6p_229_347
              · have hka_eq : ka = 233 := by omega
                subst hka_eq
                have hkb_eq : kb = 343 := by omega
                subst hkb_eq; exact ev6p_233_343
          · by_cases h_117 : ka < 241
            · by_cases h_118 : ka < 239
              · have hka_eq : ka = 235 := by omega
                subst hka_eq
                have hkb_eq : kb = 341 := by omega
                subst hkb_eq; exact ev6p_235_341
              · have hka_eq : ka = 239 := by omega
                subst hka_eq
                have hkb_eq : kb = 337 := by omega
                subst hkb_eq; exact ev6p_239_337
            · by_cases h_119 : ka < 245
              · have hka_eq : ka = 241 := by omega
                subst hka_eq
                have hkb_eq : kb = 335 := by omega
                subst hkb_eq; exact ev6p_241_335
              · by_cases h_120 : ka < 247
                · have hka_eq : ka = 245 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 331 := by omega
                  subst hkb_eq; exact ev6p_245_331
                · have hka_eq : ka = 247 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 329 := by omega
                  subst hkb_eq; exact ev6p_247_329
        · by_cases h_121 : ka < 265
          · by_cases h_122 : ka < 257
            · by_cases h_123 : ka < 253
              · have hka_eq : ka = 251 := by omega
                subst hka_eq
                have hkb_eq : kb = 325 := by omega
                subst hkb_eq; exact ev6p_251_325
              · have hka_eq : ka = 253 := by omega
                subst hka_eq
                have hkb_eq : kb = 323 := by omega
                subst hkb_eq; exact ev6p_253_323
            · by_cases h_124 : ka < 259
              · have hka_eq : ka = 257 := by omega
                subst hka_eq
                have hkb_eq : kb = 319 := by omega
                subst hkb_eq; exact ev6p_257_319
              · by_cases h_125 : ka < 263
                · have hka_eq : ka = 259 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 317 := by omega
                  subst hkb_eq; exact ev6p_259_317
                · have hka_eq : ka = 263 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 313 := by omega
                  subst hkb_eq; exact ev6p_263_313
          · by_cases h_126 : ka < 271
            · by_cases h_127 : ka < 269
              · have hka_eq : ka = 265 := by omega
                subst hka_eq
                have hkb_eq : kb = 311 := by omega
                subst hkb_eq; exact ev6p_265_311
              · have hka_eq : ka = 269 := by omega
                subst hka_eq
                have hkb_eq : kb = 307 := by omega
                subst hkb_eq; exact ev6p_269_307
            · by_cases h_128 : ka < 275
              · have hka_eq : ka = 271 := by omega
                subst hka_eq
                have hkb_eq : kb = 305 := by omega
                subst hkb_eq; exact ev6p_271_305
              · by_cases h_129 : ka < 277
                · have hka_eq : ka = 275 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 301 := by omega
                  subst hkb_eq; exact ev6p_275_301
                · have hka_eq : ka = 277 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 299 := by omega
                  subst hkb_eq; exact ev6p_277_299
      · by_cases h_130 : ka < 333
        · by_cases h_131 : ka < 323
          · by_cases h_132 : ka < 287
            · by_cases h_133 : ka < 283
              · have hka_eq : ka = 281 := by omega
                subst hka_eq
                have hkb_eq : kb = 295 := by omega
                subst hkb_eq; exact ev6p_281_295
              · have hka_eq : ka = 283 := by omega
                subst hka_eq
                have hkb_eq : kb = 293 := by omega
                subst hkb_eq; exact ev6p_283_293
            · by_cases h_134 : ka < 321
              · have hka_eq : ka = 287 := by omega
                subst hka_eq
                have hkb_eq : kb = 289 := by omega
                subst hkb_eq; exact ev6p_287_289
              · have hka_eq : ka = 321 := by omega
                subst hka_eq
                have hkb_eq : kb = 383 := by omega
                subst hkb_eq; exact ev6p_321_383
          · by_cases h_135 : ka < 327
            · by_cases h_136 : ka < 325
              · have hka_eq : ka = 323 := by omega
                subst hka_eq
                have hkb_eq : kb = 381 := by omega
                subst hkb_eq; exact ev6p_323_381
              · have hka_eq : ka = 325 := by omega
                subst hka_eq
                have hkb_eq : kb = 379 := by omega
                subst hkb_eq; exact ev6p_325_379
            · by_cases h_137 : ka < 329
              · have hka_eq : ka = 327 := by omega
                subst hka_eq
                have hkb_eq : kb = 377 := by omega
                subst hkb_eq; exact ev6p_327_377
              · by_cases h_138 : ka < 331
                · have hka_eq : ka = 329 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 375 := by omega
                  subst hkb_eq; exact ev6p_329_375
                · have hka_eq : ka = 331 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 373 := by omega
                  subst hkb_eq; exact ev6p_331_373
        · by_cases h_139 : ka < 343
          · by_cases h_140 : ka < 337
            · by_cases h_141 : ka < 335
              · have hka_eq : ka = 333 := by omega
                subst hka_eq
                have hkb_eq : kb = 371 := by omega
                subst hkb_eq; exact ev6p_333_371
              · have hka_eq : ka = 335 := by omega
                subst hka_eq
                have hkb_eq : kb = 369 := by omega
                subst hkb_eq; exact ev6p_335_369
            · by_cases h_142 : ka < 339
              · have hka_eq : ka = 337 := by omega
                subst hka_eq
                have hkb_eq : kb = 367 := by omega
                subst hkb_eq; exact ev6p_337_367
              · by_cases h_143 : ka < 341
                · have hka_eq : ka = 339 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 365 := by omega
                  subst hkb_eq; exact ev6p_339_365
                · have hka_eq : ka = 341 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 363 := by omega
                  subst hkb_eq; exact ev6p_341_363
          · by_cases h_144 : ka < 347
            · by_cases h_145 : ka < 345
              · have hka_eq : ka = 343 := by omega
                subst hka_eq
                have hkb_eq : kb = 361 := by omega
                subst hkb_eq; exact ev6p_343_361
              · have hka_eq : ka = 345 := by omega
                subst hka_eq
                have hkb_eq : kb = 359 := by omega
                subst hkb_eq; exact ev6p_345_359
            · by_cases h_146 : ka < 349
              · have hka_eq : ka = 347 := by omega
                subst hka_eq
                have hkb_eq : kb = 357 := by omega
                subst hkb_eq; exact ev6p_347_357
              · by_cases h_147 : ka < 351
                · have hka_eq : ka = 349 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 355 := by omega
                  subst hkb_eq; exact ev6p_349_355
                · have hka_eq : ka = 351 := by omega
                  subst hka_eq
                  have hkb_eq : kb = 353 := by omega
                  subst hkb_eq; exact ev6p_351_353

theorem ev6_no_coprime_sum (a b c : Nat)
    (ha : ProductRep a) (hb : ProductRep b)
    (hm : ProductRep (c / 64))
    (hlo : 1125899906842624 ≤ c) (hhi : c < 9007199254740992)
    (hdiv : c % 64 = 0) (hndiv : c % 128 ≠ 0)
    (hg : a.gcd b = 1) : a + b ≠ c := by
  intro he
  exact even_v2_no_sum_of_div (shift := 64) (by decide) (by decide) hdiv hndiv hg he
    fun m hm_eq hao hbo hmo =>
      even_v2_no_coprime_sum (shift := 64) (MOD := 384) (mLo := 17592186044416) (mHi := 140737488355328) (HI := 9007199254740992)
        (by decide) (by decide) (by decide) ev6O ev6C ev6Cm ev6hCm ev6complete ev6hPairs
        ha hb (hm_eq ▸ hm) hao hbo hmo (by omega) (by omega) (by omega) (by omega) hg
end JSP000780.Finite
