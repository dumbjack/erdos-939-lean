module
public import Erdos939.Ev5CovX1Y0
public import Erdos939.Ev5CovX1Y1
public import Erdos939.Ev5CovX1Y2
public import Erdos939.Ev5CovX1Y3
public import Erdos939.Ev5CovX1Y4
public import Erdos939.Ev5CovX1Y5
public import Erdos939.Ev5CovX1Y6
public import Erdos939.Ev5Cov7
public import Erdos939.Ev5Cov8
public import Erdos939.Ev5Cov9
public import Erdos939.Ev5Cov10
public import Erdos939.Ev5Cov11
public import Erdos939.Ev5Cov12
public import Erdos939.Ev5Cov13
public import Erdos939.Ev5Cov14
public import Erdos939.Ev5Cov15
public import Erdos939.Ev5Cov16
public import Erdos939.Ev5Cov17
public import Erdos939.Ev5Cov18
public import Erdos939.Ev5Cov19
public import Erdos939.Ev5Cov20
public import Erdos939.Ev5Cov21
public import Erdos939.Ev5Cov22
public import Erdos939.Ev5Cov23
public import Erdos939.Ev5Cov24
public import Erdos939.Ev5Cov25
public import Erdos939.Ev5Cov26
public import Erdos939.Ev5Cov27
public import Erdos939.Ev5Cov28
public import Erdos939.Ev5Cov29
public import Erdos939.Ev5Cov30
public import Erdos939.Ev5Cov31
public import Erdos939.Ev5Cov32
public import Erdos939.Ev5Cov33
public import Erdos939.Ev5Cov34
public import Erdos939.Ev5Cov35
public import Erdos939.Ev5Cov36
public import Erdos939.Ev5Cov37
public import Erdos939.Ev5Cov38
public import Erdos939.Ev5Cov39
public import Erdos939.Ev5Cov40
public import Erdos939.Ev5Cov41
public import Erdos939.Ev5Cov42
public import Erdos939.Ev5Cov43
public import Erdos939.Ev5Cov44
public import Erdos939.Ev5Cov45
public import Erdos939.Ev5Cov46
public import Erdos939.Ev5Cov47
public import Erdos939.Ev5Cov48
public import Erdos939.Ev5Cov49
public import Erdos939.Ev5Cov50
public import Erdos939.Ev5Cov51
public import Erdos939.Ev5Cov52
public import Erdos939.Ev5Cov53
public import Erdos939.Ev5Cov54

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev5cov_x1 : allOddPow 144115188075855872 (1 ^ 4) 5 (allOddZW 144115188075855872 362 141 (oddCovered 192 32 35184372088832 4503599627370496 ev5O ev5C)) 1351 1 = true := by
  refine allOddPow_split fun y hy1 hyo hylt hlt => ?_
  by_cases h_0 : y < 1057
  · by_cases h_1 : y < 33
    · exact allOddPow_sound ev5covX1Y0 (by omega) (by omega) (by omega) hlt
    · by_cases h_2 : y < 545
      · exact allOddPow_sound ev5covX1Y1 (by omega) (by omega) (by omega) hlt
      · exact allOddPow_sound ev5covX1Y2 (by omega) (by omega) (by omega) hlt
  · by_cases h_3 : y < 2081
    · by_cases h_4 : y < 1569
      · exact allOddPow_sound ev5covX1Y3 (by omega) (by omega) (by omega) hlt
      · exact allOddPow_sound ev5covX1Y4 (by omega) (by omega) (by omega) hlt
    · by_cases h_5 : y < 2593
      · exact allOddPow_sound ev5covX1Y5 (by omega) (by omega) (by omega) hlt
      · exact allOddPow_sound ev5covX1Y6 (by omega) (by omega) (by omega) hlt

theorem ev5complete : ∀ n, ProductRep n → n % 2 = 1 → n < 144115188075855872 → (oddCovered 192 32 35184372088832 4503599627370496 ev5O ev5C) n = true := by
  refine allOdd_cover_range (B4f := 9742) (B5f := 1351) (B6f := 362) (B7f := 141) (by decide) (by decide) (by decide) (by decide) ?_
  intro x hx1 hxo hxlt
  by_cases h_0 : x < 7111
  · by_cases h_1 : x < 967
    · by_cases h_2 : x < 47
      · by_cases h_3 : x < 9
        · by_cases h_4 : x < 3
          · have hx_eq : x = 1 := by omega
            subst hx_eq; exact ev5cov_x1
          · by_cases h_5 : x < 5
            · exact odd_x_of_chunk ev5cov7 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov8 (by omega) (by omega) (by omega)
        · by_cases h_6 : x < 15
          · exact odd_x_of_chunk ev5cov9 (by omega) (by omega) (by omega)
          · by_cases h_7 : x < 27
            · exact odd_x_of_chunk ev5cov10 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov11 (by omega) (by omega) (by omega)
      · by_cases h_8 : x < 223
        · by_cases h_9 : x < 81
          · exact odd_x_of_chunk ev5cov12 (by omega) (by omega) (by omega)
          · by_cases h_10 : x < 135
            · exact odd_x_of_chunk ev5cov13 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov14 (by omega) (by omega) (by omega)
        · by_cases h_11 : x < 367
          · exact odd_x_of_chunk ev5cov15 (by omega) (by omega) (by omega)
          · by_cases h_12 : x < 597
            · exact odd_x_of_chunk ev5cov16 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov17 (by omega) (by omega) (by omega)
    · by_cases h_13 : x < 4039
      · by_cases h_14 : x < 2503
        · by_cases h_15 : x < 1479
          · exact odd_x_of_chunk ev5cov18 (by omega) (by omega) (by omega)
          · by_cases h_16 : x < 1991
            · exact odd_x_of_chunk ev5cov19 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov20 (by omega) (by omega) (by omega)
        · by_cases h_17 : x < 3015
          · exact odd_x_of_chunk ev5cov21 (by omega) (by omega) (by omega)
          · by_cases h_18 : x < 3527
            · exact odd_x_of_chunk ev5cov22 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov23 (by omega) (by omega) (by omega)
      · by_cases h_19 : x < 5575
        · by_cases h_20 : x < 4551
          · exact odd_x_of_chunk ev5cov24 (by omega) (by omega) (by omega)
          · by_cases h_21 : x < 5063
            · exact odd_x_of_chunk ev5cov25 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov26 (by omega) (by omega) (by omega)
        · by_cases h_22 : x < 6087
          · exact odd_x_of_chunk ev5cov27 (by omega) (by omega) (by omega)
          · by_cases h_23 : x < 6599
            · exact odd_x_of_chunk ev5cov28 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov29 (by omega) (by omega) (by omega)
  · by_cases h_24 : x < 13255
    · by_cases h_25 : x < 10183
      · by_cases h_26 : x < 8647
        · by_cases h_27 : x < 7623
          · exact odd_x_of_chunk ev5cov30 (by omega) (by omega) (by omega)
          · by_cases h_28 : x < 8135
            · exact odd_x_of_chunk ev5cov31 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov32 (by omega) (by omega) (by omega)
        · by_cases h_29 : x < 9159
          · exact odd_x_of_chunk ev5cov33 (by omega) (by omega) (by omega)
          · by_cases h_30 : x < 9671
            · exact odd_x_of_chunk ev5cov34 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov35 (by omega) (by omega) (by omega)
      · by_cases h_31 : x < 11719
        · by_cases h_32 : x < 10695
          · exact odd_x_of_chunk ev5cov36 (by omega) (by omega) (by omega)
          · by_cases h_33 : x < 11207
            · exact odd_x_of_chunk ev5cov37 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov38 (by omega) (by omega) (by omega)
        · by_cases h_34 : x < 12231
          · exact odd_x_of_chunk ev5cov39 (by omega) (by omega) (by omega)
          · by_cases h_35 : x < 12743
            · exact odd_x_of_chunk ev5cov40 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov41 (by omega) (by omega) (by omega)
    · by_cases h_36 : x < 16327
      · by_cases h_37 : x < 14791
        · by_cases h_38 : x < 13767
          · exact odd_x_of_chunk ev5cov42 (by omega) (by omega) (by omega)
          · by_cases h_39 : x < 14279
            · exact odd_x_of_chunk ev5cov43 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov44 (by omega) (by omega) (by omega)
        · by_cases h_40 : x < 15303
          · exact odd_x_of_chunk ev5cov45 (by omega) (by omega) (by omega)
          · by_cases h_41 : x < 15815
            · exact odd_x_of_chunk ev5cov46 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov47 (by omega) (by omega) (by omega)
      · by_cases h_42 : x < 17863
        · by_cases h_43 : x < 16839
          · exact odd_x_of_chunk ev5cov48 (by omega) (by omega) (by omega)
          · by_cases h_44 : x < 17351
            · exact odd_x_of_chunk ev5cov49 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov50 (by omega) (by omega) (by omega)
        · by_cases h_45 : x < 18887
          · by_cases h_46 : x < 18375
            · exact odd_x_of_chunk ev5cov51 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov52 (by omega) (by omega) (by omega)
          · by_cases h_47 : x < 19399
            · exact odd_x_of_chunk ev5cov53 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev5cov54 (by omega) (by omega) (by omega)
end JSP000780.Finite
