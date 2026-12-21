module
public import Erdos939.Ev4CovX1Y0
public import Erdos939.Ev4CovX1Y1
public import Erdos939.Ev4CovX1Y2
public import Erdos939.Ev4CovX1Y3
public import Erdos939.Ev4CovX1Y4
public import Erdos939.Ev4CovX1Y5
public import Erdos939.Ev4CovX1Y6
public import Erdos939.Ev4CovX1Y7
public import Erdos939.Ev4Cov8
public import Erdos939.Ev4Cov9
public import Erdos939.Ev4Cov10
public import Erdos939.Ev4Cov11
public import Erdos939.Ev4Cov12
public import Erdos939.Ev4Cov13
public import Erdos939.Ev4Cov14
public import Erdos939.Ev4Cov15
public import Erdos939.Ev4Cov16
public import Erdos939.Ev4Cov17
public import Erdos939.Ev4Cov18
public import Erdos939.Ev4Cov19
public import Erdos939.Ev4Cov20
public import Erdos939.Ev4Cov21
public import Erdos939.Ev4Cov22
public import Erdos939.Ev4Cov23
public import Erdos939.Ev4Cov24
public import Erdos939.Ev4Cov25
public import Erdos939.Ev4Cov26
public import Erdos939.Ev4Cov27
public import Erdos939.Ev4Cov28
public import Erdos939.Ev4Cov29
public import Erdos939.Ev4Cov30
public import Erdos939.Ev4Cov31
public import Erdos939.Ev4Cov32
public import Erdos939.Ev4Cov33
public import Erdos939.Ev4Cov34
public import Erdos939.Ev4Cov35
public import Erdos939.Ev4Cov36
public import Erdos939.Ev4Cov37
public import Erdos939.Ev4Cov38
public import Erdos939.Ev4Cov39
public import Erdos939.Ev4Cov40
public import Erdos939.Ev4Cov41
public import Erdos939.Ev4Cov42
public import Erdos939.Ev4Cov43
public import Erdos939.Ev4Cov44
public import Erdos939.Ev4Cov45
public import Erdos939.Ev4Cov46
public import Erdos939.Ev4Cov47
public import Erdos939.Ev4Cov48
public import Erdos939.Ev4Cov49
public import Erdos939.Ev4Cov50
public import Erdos939.Ev4Cov51
public import Erdos939.Ev4Cov52
public import Erdos939.Ev4Cov53
public import Erdos939.Ev4Cov54
public import Erdos939.Ev4Cov55
public import Erdos939.Ev4Cov56
public import Erdos939.Ev4Cov57
public import Erdos939.Ev4Cov58
public import Erdos939.Ev4Cov59
public import Erdos939.Ev4Cov60
public import Erdos939.Ev4Cov61
public import Erdos939.Ev4Cov62
public import Erdos939.Ev4Cov63
public import Erdos939.Ev4Cov64

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev4cov_x1 : allOddPow 288230376151711744 (1 ^ 4) 5 (allOddZW 288230376151711744 406 156 (oddCovered 96 16 70368744177664 18014398509481984 ev4O ev4C)) 1552 1 = true := by
  refine allOddPow_split fun y hy1 hyo hylt hlt => ?_
  by_cases h_0 : y < 1557
  · by_cases h_1 : y < 533
    · by_cases h_2 : y < 21
      · exact allOddPow_sound ev4covX1Y0 (by omega) (by omega) (by omega) hlt
      · exact allOddPow_sound ev4covX1Y1 (by omega) (by omega) (by omega) hlt
    · by_cases h_3 : y < 1045
      · exact allOddPow_sound ev4covX1Y2 (by omega) (by omega) (by omega) hlt
      · exact allOddPow_sound ev4covX1Y3 (by omega) (by omega) (by omega) hlt
  · by_cases h_4 : y < 2581
    · by_cases h_5 : y < 2069
      · exact allOddPow_sound ev4covX1Y4 (by omega) (by omega) (by omega) hlt
      · exact allOddPow_sound ev4covX1Y5 (by omega) (by omega) (by omega) hlt
    · by_cases h_6 : y < 3093
      · exact allOddPow_sound ev4covX1Y6 (by omega) (by omega) (by omega) hlt
      · exact allOddPow_sound ev4covX1Y7 (by omega) (by omega) (by omega) hlt

theorem ev4complete : ∀ n, ProductRep n → n % 2 = 1 → n < 288230376151711744 → (oddCovered 96 16 70368744177664 18014398509481984 ev4O ev4C) n = true := by
  refine allOdd_cover_range (B4f := 11585) (B5f := 1552) (B6f := 406) (B7f := 156) (by decide) (by decide) (by decide) (by decide) ?_
  intro x hx1 hxo hxlt
  by_cases h_0 : x < 8471
  · by_cases h_1 : x < 863
    · by_cases h_2 : x < 43
      · by_cases h_3 : x < 7
        · by_cases h_4 : x < 3
          · have hx_eq : x = 1 := by omega
            subst hx_eq; exact ev4cov_x1
          · by_cases h_5 : x < 5
            · exact odd_x_of_chunk ev4cov8 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov9 (by omega) (by omega) (by omega)
        · by_cases h_6 : x < 17
          · by_cases h_7 : x < 11
            · exact odd_x_of_chunk ev4cov10 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov11 (by omega) (by omega) (by omega)
          · by_cases h_8 : x < 27
            · exact odd_x_of_chunk ev4cov12 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov13 (by omega) (by omega) (by omega)
      · by_cases h_9 : x < 163
        · by_cases h_10 : x < 67
          · exact odd_x_of_chunk ev4cov14 (by omega) (by omega) (by omega)
          · by_cases h_11 : x < 105
            · exact odd_x_of_chunk ev4cov15 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov16 (by omega) (by omega) (by omega)
        · by_cases h_12 : x < 381
          · by_cases h_13 : x < 251
            · exact odd_x_of_chunk ev4cov17 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov18 (by omega) (by omega) (by omega)
          · by_cases h_14 : x < 575
            · exact odd_x_of_chunk ev4cov19 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov20 (by omega) (by omega) (by omega)
    · by_cases h_15 : x < 4375
      · by_cases h_16 : x < 2327
        · by_cases h_17 : x < 1303
          · exact odd_x_of_chunk ev4cov21 (by omega) (by omega) (by omega)
          · by_cases h_18 : x < 1815
            · exact odd_x_of_chunk ev4cov22 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov23 (by omega) (by omega) (by omega)
        · by_cases h_19 : x < 3351
          · by_cases h_20 : x < 2839
            · exact odd_x_of_chunk ev4cov24 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov25 (by omega) (by omega) (by omega)
          · by_cases h_21 : x < 3863
            · exact odd_x_of_chunk ev4cov26 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov27 (by omega) (by omega) (by omega)
      · by_cases h_22 : x < 6423
        · by_cases h_23 : x < 5399
          · by_cases h_24 : x < 4887
            · exact odd_x_of_chunk ev4cov28 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov29 (by omega) (by omega) (by omega)
          · by_cases h_25 : x < 5911
            · exact odd_x_of_chunk ev4cov30 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov31 (by omega) (by omega) (by omega)
        · by_cases h_26 : x < 7447
          · by_cases h_27 : x < 6935
            · exact odd_x_of_chunk ev4cov32 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov33 (by omega) (by omega) (by omega)
          · by_cases h_28 : x < 7959
            · exact odd_x_of_chunk ev4cov34 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov35 (by omega) (by omega) (by omega)
  · by_cases h_29 : x < 15639
    · by_cases h_30 : x < 12055
      · by_cases h_31 : x < 10007
        · by_cases h_32 : x < 8983
          · exact odd_x_of_chunk ev4cov36 (by omega) (by omega) (by omega)
          · by_cases h_33 : x < 9495
            · exact odd_x_of_chunk ev4cov37 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov38 (by omega) (by omega) (by omega)
        · by_cases h_34 : x < 11031
          · by_cases h_35 : x < 10519
            · exact odd_x_of_chunk ev4cov39 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov40 (by omega) (by omega) (by omega)
          · by_cases h_36 : x < 11543
            · exact odd_x_of_chunk ev4cov41 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov42 (by omega) (by omega) (by omega)
      · by_cases h_37 : x < 13591
        · by_cases h_38 : x < 12567
          · exact odd_x_of_chunk ev4cov43 (by omega) (by omega) (by omega)
          · by_cases h_39 : x < 13079
            · exact odd_x_of_chunk ev4cov44 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov45 (by omega) (by omega) (by omega)
        · by_cases h_40 : x < 14615
          · by_cases h_41 : x < 14103
            · exact odd_x_of_chunk ev4cov46 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov47 (by omega) (by omega) (by omega)
          · by_cases h_42 : x < 15127
            · exact odd_x_of_chunk ev4cov48 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov49 (by omega) (by omega) (by omega)
    · by_cases h_43 : x < 19223
      · by_cases h_44 : x < 17175
        · by_cases h_45 : x < 16151
          · exact odd_x_of_chunk ev4cov50 (by omega) (by omega) (by omega)
          · by_cases h_46 : x < 16663
            · exact odd_x_of_chunk ev4cov51 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov52 (by omega) (by omega) (by omega)
        · by_cases h_47 : x < 18199
          · by_cases h_48 : x < 17687
            · exact odd_x_of_chunk ev4cov53 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov54 (by omega) (by omega) (by omega)
          · by_cases h_49 : x < 18711
            · exact odd_x_of_chunk ev4cov55 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov56 (by omega) (by omega) (by omega)
      · by_cases h_50 : x < 21271
        · by_cases h_51 : x < 20247
          · by_cases h_52 : x < 19735
            · exact odd_x_of_chunk ev4cov57 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov58 (by omega) (by omega) (by omega)
          · by_cases h_53 : x < 20759
            · exact odd_x_of_chunk ev4cov59 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov60 (by omega) (by omega) (by omega)
        · by_cases h_54 : x < 22295
          · by_cases h_55 : x < 21783
            · exact odd_x_of_chunk ev4cov61 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov62 (by omega) (by omega) (by omega)
          · by_cases h_56 : x < 22807
            · exact odd_x_of_chunk ev4cov63 (by omega) (by omega) (by omega)
            · exact odd_x_of_chunk ev4cov64 (by omega) (by omega) (by omega)
end JSP000780.Finite
