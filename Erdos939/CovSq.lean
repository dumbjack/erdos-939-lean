module
public import Erdos939.CovSq1_0
public import Erdos939.CovSq1_1
public import Erdos939.CovSq1_2
public import Erdos939.CovSq1_3
public import Erdos939.CovSq1_4
public import Erdos939.CovSq1_5
public import Erdos939.CovSq1_6
public import Erdos939.CovSq1_7
public import Erdos939.CovSq1_8
public import Erdos939.CovSq1_9
public import Erdos939.CovSq3_0
public import Erdos939.CovSq3_1
public import Erdos939.CovSq3_2
public import Erdos939.CovSq3_3
public import Erdos939.CovSq3_4
public import Erdos939.CovSq3_5

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem oddSqComplete {s u v : Nat} (hs : 0 < s) (hso : s % 2 = 1) (hle : s ≤ sieveOddXMAX)
    (hu : 0 < u) (hv : 0 < v) (heq : s = u ^ 2 * v ^ 3) : (oSqAll ((s ^ 2) % 240)).has (s ^ 2) = true := by
  refine fast_cover_odd_sq (L := sieveOddXMAX) (B2 := 75673) (B3 := 1789) (by decide) ?_ ?_ (by decide) hs hso hle u v hu hv heq
  · intro u huo hule
    have hule' : u ≤ 75673 := by
      by_cases h : u ≤ 75673
      · exact h
      · exact absurd (Nat.pow_le_pow_left (show 75674 ≤ u by omega) 2) (Nat.not_le_of_gt (Nat.lt_of_le_of_lt hule (by decide)))
    by_cases h0 : u / 2 < 4000
    · simpa using sqRootSliceAt_complete hCovSq1_0 huo (by omega) (by omega) (by simpa using hule)
    by_cases h1 : u / 2 < 8000
    · simpa using sqRootSliceAt_complete hCovSq1_1 huo (by omega) (by omega) (by simpa using hule)
    by_cases h2 : u / 2 < 12000
    · simpa using sqRootSliceAt_complete hCovSq1_2 huo (by omega) (by omega) (by simpa using hule)
    by_cases h3 : u / 2 < 16000
    · simpa using sqRootSliceAt_complete hCovSq1_3 huo (by omega) (by omega) (by simpa using hule)
    by_cases h4 : u / 2 < 20000
    · simpa using sqRootSliceAt_complete hCovSq1_4 huo (by omega) (by omega) (by simpa using hule)
    by_cases h5 : u / 2 < 24000
    · simpa using sqRootSliceAt_complete hCovSq1_5 huo (by omega) (by omega) (by simpa using hule)
    by_cases h6 : u / 2 < 28000
    · simpa using sqRootSliceAt_complete hCovSq1_6 huo (by omega) (by omega) (by simpa using hule)
    by_cases h7 : u / 2 < 32000
    · simpa using sqRootSliceAt_complete hCovSq1_7 huo (by omega) (by omega) (by simpa using hule)
    by_cases h8 : u / 2 < 36000
    · simpa using sqRootSliceAt_complete hCovSq1_8 huo (by omega) (by omega) (by simpa using hule)
    simpa using sqRootSliceAt_complete hCovSq1_9 huo (by omega) (by omega) (by simpa using hule)
  · intro v hv3 hvle hvo
    by_cases h0 : v < 5
    · have h := List.all_eq_true.mp hCovSq3_0 v (List.mem_range'_1.mpr (by omega)); simpa [hvo] using h
    by_cases h1 : v < 7
    · have h := List.all_eq_true.mp hCovSq3_1 v (List.mem_range'_1.mpr (by omega)); simpa [hvo] using h
    by_cases h2 : v < 11
    · have h := List.all_eq_true.mp hCovSq3_2 v (List.mem_range'_1.mpr (by omega)); simpa [hvo] using h
    by_cases h3 : v < 23
    · have h := List.all_eq_true.mp hCovSq3_3 v (List.mem_range'_1.mpr (by omega)); simpa [hvo] using h
    by_cases h4 : v < 87
    · have h := List.all_eq_true.mp hCovSq3_4 v (List.mem_range'_1.mpr (by omega)); simpa [hvo] using h
    have h := List.all_eq_true.mp hCovSq3_5 v (List.mem_range'_1.mpr (by omega)); simpa [hvo] using h
end JSP000780.Finite
