module
public import Erdos939.Ev6CovX1Y0
public import Erdos939.Ev6CovX1Y1
public import Erdos939.Ev6CovX1Y2
public import Erdos939.Ev6CovX1Y3
public import Erdos939.Ev6Cov4
public import Erdos939.Ev6Cov5
public import Erdos939.Ev6Cov6
public import Erdos939.Ev6Cov7
public import Erdos939.Ev6Cov8
public import Erdos939.Ev6Cov9
public import Erdos939.Ev6Cov10
public import Erdos939.Ev6Cov11
public import Erdos939.Ev6Cov12
public import Erdos939.Ev6Cov13
public import Erdos939.Ev6Cov14
public import Erdos939.Ev6Cov15
public import Erdos939.Ev6Cov16
public import Erdos939.Ev6Cov17
public import Erdos939.Ev6Cov18
public import Erdos939.Ev6Cov19
public import Erdos939.Ev6Cov20
public import Erdos939.Ev6Cov21
public import Erdos939.Ev6Cov22
public import Erdos939.Ev6Cov23
public import Erdos939.Ev6Cov24
public import Erdos939.Ev6Cov25
public import Erdos939.Ev6Cov26

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem ev6cov_x1 : allOddPow 9007199254740992 (1 ^ 4) 5 (allOddZW 9007199254740992 228 95 (oddCovered 384 64 17592186044416 140737488355328 ev6O ev6C)) 776 1 = true := by
  refine allOddPow_split fun y hy1 hyo hylt hlt => ?_
  by_cases h_0 : y < 937
  · by_cases h_1 : y < 425
    · exact allOddPow_sound ev6covX1Y0 (by omega) (by omega) (by omega) hlt
    · exact allOddPow_sound ev6covX1Y1 (by omega) (by omega) (by omega) hlt
  · by_cases h_2 : y < 1449
    · exact allOddPow_sound ev6covX1Y2 (by omega) (by omega) (by omega) hlt
    · exact allOddPow_sound ev6covX1Y3 (by omega) (by omega) (by omega) hlt

theorem ev6complete : ∀ n, ProductRep n → n % 2 = 1 → n < 9007199254740992 → (oddCovered 384 64 17592186044416 140737488355328 ev6O ev6C) n = true := by
  refine allOdd_cover_range (B4f := 4871) (B5f := 776) (B6f := 228) (B7f := 95) (by decide) (by decide) (by decide) (by decide) ?_
  intro x hx1 hxo hxlt
  by_cases h_0 : x < 3609
  · by_cases h_1 : x < 537
    · by_cases h_2 : x < 27
      · by_cases h_3 : x < 3
        · have hx_eq : x = 1 := by omega
          subst hx_eq; exact ev6cov_x1
        · by_cases h_4 : x < 9
          · exact odd_x_of_chunk ev6cov4 (by omega) (by omega) (by omega)
          · exact odd_x_of_chunk ev6cov5 (by omega) (by omega) (by omega)
      · by_cases h_5 : x < 75
        · exact odd_x_of_chunk ev6cov6 (by omega) (by omega) (by omega)
        · by_cases h_6 : x < 203
          · exact odd_x_of_chunk ev6cov7 (by omega) (by omega) (by omega)
          · exact odd_x_of_chunk ev6cov8 (by omega) (by omega) (by omega)
    · by_cases h_7 : x < 2073
      · by_cases h_8 : x < 1049
        · exact odd_x_of_chunk ev6cov9 (by omega) (by omega) (by omega)
        · by_cases h_9 : x < 1561
          · exact odd_x_of_chunk ev6cov10 (by omega) (by omega) (by omega)
          · exact odd_x_of_chunk ev6cov11 (by omega) (by omega) (by omega)
      · by_cases h_10 : x < 2585
        · exact odd_x_of_chunk ev6cov12 (by omega) (by omega) (by omega)
        · by_cases h_11 : x < 3097
          · exact odd_x_of_chunk ev6cov13 (by omega) (by omega) (by omega)
          · exact odd_x_of_chunk ev6cov14 (by omega) (by omega) (by omega)
  · by_cases h_12 : x < 6681
    · by_cases h_13 : x < 5145
      · by_cases h_14 : x < 4121
        · exact odd_x_of_chunk ev6cov15 (by omega) (by omega) (by omega)
        · by_cases h_15 : x < 4633
          · exact odd_x_of_chunk ev6cov16 (by omega) (by omega) (by omega)
          · exact odd_x_of_chunk ev6cov17 (by omega) (by omega) (by omega)
      · by_cases h_16 : x < 5657
        · exact odd_x_of_chunk ev6cov18 (by omega) (by omega) (by omega)
        · by_cases h_17 : x < 6169
          · exact odd_x_of_chunk ev6cov19 (by omega) (by omega) (by omega)
          · exact odd_x_of_chunk ev6cov20 (by omega) (by omega) (by omega)
    · by_cases h_18 : x < 8217
      · by_cases h_19 : x < 7193
        · exact odd_x_of_chunk ev6cov21 (by omega) (by omega) (by omega)
        · by_cases h_20 : x < 7705
          · exact odd_x_of_chunk ev6cov22 (by omega) (by omega) (by omega)
          · exact odd_x_of_chunk ev6cov23 (by omega) (by omega) (by omega)
      · by_cases h_21 : x < 8729
        · exact odd_x_of_chunk ev6cov24 (by omega) (by omega) (by omega)
        · by_cases h_22 : x < 9241
          · exact odd_x_of_chunk ev6cov25 (by omega) (by omega) (by omega)
          · exact odd_x_of_chunk ev6cov26 (by omega) (by omega) (by omega)
end JSP000780.Finite
