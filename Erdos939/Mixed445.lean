module
public import Erdos939.Mask50Cov
public import Erdos939.Mask51
public import Erdos939.Mixed445COK
public import Erdos939.Mixed445MEvRevOK
public import Erdos939.Mixed445DEvRevOK
public import Erdos939.Mixed445DCov
public import Erdos939.Mixed445ScanA1
public import Erdos939.Mixed445ScanA3
public import Erdos939.Mixed445ScanA5
public import Erdos939.Mixed445ScanA7
public import Erdos939.Mixed445ScanA9
public import Erdos939.Mixed445ScanA11
public import Erdos939.Mixed445ScanA13
public import Erdos939.Mixed445ScanA15
public import Erdos939.Mixed445ScanA17
public import Erdos939.Mixed445ScanA19
public import Erdos939.Mixed445ScanA21
public import Erdos939.Mixed445ScanA23
public import Erdos939.Mixed445ScanA25
public import Erdos939.Mixed445ScanA27
public import Erdos939.Mixed445ScanA29
public import Erdos939.Mixed445ScanA31
public import Erdos939.Mixed445ScanA33
public import Erdos939.Mixed445ScanA35
public import Erdos939.Mixed445ScanA37
public import Erdos939.Mixed445ScanA39
public import Erdos939.Mixed445ScanA41
public import Erdos939.Mixed445ScanA43
public import Erdos939.Mixed445ScanA45
public import Erdos939.Mixed445ScanA47
public import Erdos939.Mixed445ScanB1
public import Erdos939.Mixed445ScanB3
public import Erdos939.Mixed445ScanB5
public import Erdos939.Mixed445ScanB7
public import Erdos939.Mixed445ScanB9
public import Erdos939.Mixed445ScanB11
public import Erdos939.Mixed445ScanB13
public import Erdos939.Mixed445ScanB15
public import Erdos939.Mixed445ScanB17
public import Erdos939.Mixed445ScanB19
public import Erdos939.Mixed445ScanB21
public import Erdos939.Mixed445ScanB23
public import Erdos939.Mixed445ScanB25
public import Erdos939.Mixed445ScanB27
public import Erdos939.Mixed445ScanB29
public import Erdos939.Mixed445ScanB31
public import Erdos939.Mixed445ScanB33
public import Erdos939.Mixed445ScanB35
public import Erdos939.Mixed445ScanB37
public import Erdos939.Mixed445ScanB39
public import Erdos939.Mixed445ScanB41
public import Erdos939.Mixed445ScanB43
public import Erdos939.Mixed445ScanB45
public import Erdos939.Mixed445ScanB47
public import Erdos939.Mixed445ScanC1
public import Erdos939.Mixed445ScanC3
public import Erdos939.Mixed445ScanC5
public import Erdos939.Mixed445ScanC7
public import Erdos939.Mixed445ScanC9
public import Erdos939.Mixed445ScanC11
public import Erdos939.Mixed445ScanC13
public import Erdos939.Mixed445ScanC15
public import Erdos939.Mixed445ScanC17
public import Erdos939.Mixed445ScanC19
public import Erdos939.Mixed445ScanC21
public import Erdos939.Mixed445ScanC23
public import Erdos939.Mixed445ScanC25
public import Erdos939.Mixed445ScanC27
public import Erdos939.Mixed445ScanC29
public import Erdos939.Mixed445ScanC31
public import Erdos939.Mixed445ScanC33
public import Erdos939.Mixed445ScanC35
public import Erdos939.Mixed445ScanC37
public import Erdos939.Mixed445ScanC39
public import Erdos939.Mixed445ScanC41
public import Erdos939.Mixed445ScanC43
public import Erdos939.Mixed445ScanC45
public import Erdos939.Mixed445ScanC47

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem mx445AAll : ∀ kx kc, kx < 48 → kc < 48 → kx % 2 = 1 → kc % 2 = 1 →
    kx % 16 = kc % 16 → ¬ (kx % 3 = 0 ∧ kc % 3 = 0) →
    revDiffPairsOK (m50EmRev ((kc + 48 - kx) % 3)) (m50O kx).values (mx445C kc) := by
  intro kx kc hkx hkc hox hoc h16 hn3
  have h_kx : kx = 1 ∨ kx = 3 ∨ kx = 5 ∨ kx = 7 ∨ kx = 9 ∨ kx = 11 ∨ kx = 13 ∨ kx = 15 ∨ kx = 17 ∨ kx = 19 ∨ kx = 21 ∨ kx = 23 ∨ kx = 25 ∨ kx = 27 ∨ kx = 29 ∨ kx = 31 ∨ kx = 33 ∨ kx = 35 ∨ kx = 37 ∨ kx = 39 ∨ kx = 41 ∨ kx = 43 ∨ kx = 45 ∨ kx = 47 := by omega
  rcases h_kx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hkcs : kc = 1 ∨ kc = 17 ∨ kc = 33 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_1_1
    · exact mx445A_1_17
    · exact mx445A_1_33
  · have hkcs : kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445A_3_19
    · exact mx445A_3_35
  · have hkcs : kc = 5 ∨ kc = 21 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_5_5
    · exact mx445A_5_21
    · exact mx445A_5_37
  · have hkcs : kc = 7 ∨ kc = 23 ∨ kc = 39 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_7_7
    · exact mx445A_7_23
    · exact mx445A_7_39
  · have hkcs : kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445A_9_25
    · exact mx445A_9_41
  · have hkcs : kc = 11 ∨ kc = 27 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_11_11
    · exact mx445A_11_27
    · exact mx445A_11_43
  · have hkcs : kc = 13 ∨ kc = 29 ∨ kc = 45 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_13_13
    · exact mx445A_13_29
    · exact mx445A_13_45
  · have hkcs : kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445A_15_31
    · exact mx445A_15_47
  · have hkcs : kc = 1 ∨ kc = 17 ∨ kc = 33 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_17_1
    · exact mx445A_17_17
    · exact mx445A_17_33
  · have hkcs : kc = 3 ∨ kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_19_3
    · exact mx445A_19_19
    · exact mx445A_19_35
  · have hkcs : kc = 5 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445A_21_5
    · exact mx445A_21_37
  · have hkcs : kc = 7 ∨ kc = 23 ∨ kc = 39 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_23_7
    · exact mx445A_23_23
    · exact mx445A_23_39
  · have hkcs : kc = 9 ∨ kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_25_9
    · exact mx445A_25_25
    · exact mx445A_25_41
  · have hkcs : kc = 11 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445A_27_11
    · exact mx445A_27_43
  · have hkcs : kc = 13 ∨ kc = 29 ∨ kc = 45 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_29_13
    · exact mx445A_29_29
    · exact mx445A_29_45
  · have hkcs : kc = 15 ∨ kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_31_15
    · exact mx445A_31_31
    · exact mx445A_31_47
  · have hkcs : kc = 1 ∨ kc = 17 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445A_33_1
    · exact mx445A_33_17
  · have hkcs : kc = 3 ∨ kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_35_3
    · exact mx445A_35_19
    · exact mx445A_35_35
  · have hkcs : kc = 5 ∨ kc = 21 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_37_5
    · exact mx445A_37_21
    · exact mx445A_37_37
  · have hkcs : kc = 7 ∨ kc = 23 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445A_39_7
    · exact mx445A_39_23
  · have hkcs : kc = 9 ∨ kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_41_9
    · exact mx445A_41_25
    · exact mx445A_41_41
  · have hkcs : kc = 11 ∨ kc = 27 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_43_11
    · exact mx445A_43_27
    · exact mx445A_43_43
  · have hkcs : kc = 13 ∨ kc = 29 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445A_45_13
    · exact mx445A_45_29
  · have hkcs : kc = 15 ∨ kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445A_47_15
    · exact mx445A_47_31
    · exact mx445A_47_47

theorem mx445BAll : ∀ kx kc, kx < 48 → kc < 48 → kx % 2 = 1 → kc % 2 = 1 →
    kx % 16 = kc % 16 → ¬ (kx % 3 = 0 ∧ kc % 3 = 0) →
    revDiffPairsOK (d51EmRev ((kc + 48 - kx) % 3)) (m50O kx).values (mx445C kc) := by
  intro kx kc hkx hkc hox hoc h16 hn3
  have h_kx : kx = 1 ∨ kx = 3 ∨ kx = 5 ∨ kx = 7 ∨ kx = 9 ∨ kx = 11 ∨ kx = 13 ∨ kx = 15 ∨ kx = 17 ∨ kx = 19 ∨ kx = 21 ∨ kx = 23 ∨ kx = 25 ∨ kx = 27 ∨ kx = 29 ∨ kx = 31 ∨ kx = 33 ∨ kx = 35 ∨ kx = 37 ∨ kx = 39 ∨ kx = 41 ∨ kx = 43 ∨ kx = 45 ∨ kx = 47 := by omega
  rcases h_kx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hkcs : kc = 1 ∨ kc = 17 ∨ kc = 33 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_1_1
    · exact mx445B_1_17
    · exact mx445B_1_33
  · have hkcs : kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445B_3_19
    · exact mx445B_3_35
  · have hkcs : kc = 5 ∨ kc = 21 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_5_5
    · exact mx445B_5_21
    · exact mx445B_5_37
  · have hkcs : kc = 7 ∨ kc = 23 ∨ kc = 39 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_7_7
    · exact mx445B_7_23
    · exact mx445B_7_39
  · have hkcs : kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445B_9_25
    · exact mx445B_9_41
  · have hkcs : kc = 11 ∨ kc = 27 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_11_11
    · exact mx445B_11_27
    · exact mx445B_11_43
  · have hkcs : kc = 13 ∨ kc = 29 ∨ kc = 45 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_13_13
    · exact mx445B_13_29
    · exact mx445B_13_45
  · have hkcs : kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445B_15_31
    · exact mx445B_15_47
  · have hkcs : kc = 1 ∨ kc = 17 ∨ kc = 33 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_17_1
    · exact mx445B_17_17
    · exact mx445B_17_33
  · have hkcs : kc = 3 ∨ kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_19_3
    · exact mx445B_19_19
    · exact mx445B_19_35
  · have hkcs : kc = 5 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445B_21_5
    · exact mx445B_21_37
  · have hkcs : kc = 7 ∨ kc = 23 ∨ kc = 39 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_23_7
    · exact mx445B_23_23
    · exact mx445B_23_39
  · have hkcs : kc = 9 ∨ kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_25_9
    · exact mx445B_25_25
    · exact mx445B_25_41
  · have hkcs : kc = 11 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445B_27_11
    · exact mx445B_27_43
  · have hkcs : kc = 13 ∨ kc = 29 ∨ kc = 45 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_29_13
    · exact mx445B_29_29
    · exact mx445B_29_45
  · have hkcs : kc = 15 ∨ kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_31_15
    · exact mx445B_31_31
    · exact mx445B_31_47
  · have hkcs : kc = 1 ∨ kc = 17 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445B_33_1
    · exact mx445B_33_17
  · have hkcs : kc = 3 ∨ kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_35_3
    · exact mx445B_35_19
    · exact mx445B_35_35
  · have hkcs : kc = 5 ∨ kc = 21 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_37_5
    · exact mx445B_37_21
    · exact mx445B_37_37
  · have hkcs : kc = 7 ∨ kc = 23 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445B_39_7
    · exact mx445B_39_23
  · have hkcs : kc = 9 ∨ kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_41_9
    · exact mx445B_41_25
    · exact mx445B_41_41
  · have hkcs : kc = 11 ∨ kc = 27 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_43_11
    · exact mx445B_43_27
    · exact mx445B_43_43
  · have hkcs : kc = 13 ∨ kc = 29 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445B_45_13
    · exact mx445B_45_29
  · have hkcs : kc = 15 ∨ kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445B_47_15
    · exact mx445B_47_31
    · exact mx445B_47_47

theorem mx445CAll : ∀ kx kc, kx < 48 → kc < 48 → kx % 2 = 1 → kc % 2 = 1 →
    kx % 16 = kc % 16 → ¬ (kx % 3 = 0 ∧ kc % 3 = 0) →
    revDiffPairsOK (m50EmRev ((kc + 48 - kx) % 3)) (d51O kx).values (mx445C kc) := by
  intro kx kc hkx hkc hox hoc h16 hn3
  have h_kx : kx = 1 ∨ kx = 3 ∨ kx = 5 ∨ kx = 7 ∨ kx = 9 ∨ kx = 11 ∨ kx = 13 ∨ kx = 15 ∨ kx = 17 ∨ kx = 19 ∨ kx = 21 ∨ kx = 23 ∨ kx = 25 ∨ kx = 27 ∨ kx = 29 ∨ kx = 31 ∨ kx = 33 ∨ kx = 35 ∨ kx = 37 ∨ kx = 39 ∨ kx = 41 ∨ kx = 43 ∨ kx = 45 ∨ kx = 47 := by omega
  rcases h_kx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hkcs : kc = 1 ∨ kc = 17 ∨ kc = 33 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_1_1
    · exact mx445C_1_17
    · exact mx445C_1_33
  · have hkcs : kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445C_3_19
    · exact mx445C_3_35
  · have hkcs : kc = 5 ∨ kc = 21 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_5_5
    · exact mx445C_5_21
    · exact mx445C_5_37
  · have hkcs : kc = 7 ∨ kc = 23 ∨ kc = 39 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_7_7
    · exact mx445C_7_23
    · exact mx445C_7_39
  · have hkcs : kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445C_9_25
    · exact mx445C_9_41
  · have hkcs : kc = 11 ∨ kc = 27 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_11_11
    · exact mx445C_11_27
    · exact mx445C_11_43
  · have hkcs : kc = 13 ∨ kc = 29 ∨ kc = 45 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_13_13
    · exact mx445C_13_29
    · exact mx445C_13_45
  · have hkcs : kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445C_15_31
    · exact mx445C_15_47
  · have hkcs : kc = 1 ∨ kc = 17 ∨ kc = 33 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_17_1
    · exact mx445C_17_17
    · exact mx445C_17_33
  · have hkcs : kc = 3 ∨ kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_19_3
    · exact mx445C_19_19
    · exact mx445C_19_35
  · have hkcs : kc = 5 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445C_21_5
    · exact mx445C_21_37
  · have hkcs : kc = 7 ∨ kc = 23 ∨ kc = 39 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_23_7
    · exact mx445C_23_23
    · exact mx445C_23_39
  · have hkcs : kc = 9 ∨ kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_25_9
    · exact mx445C_25_25
    · exact mx445C_25_41
  · have hkcs : kc = 11 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445C_27_11
    · exact mx445C_27_43
  · have hkcs : kc = 13 ∨ kc = 29 ∨ kc = 45 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_29_13
    · exact mx445C_29_29
    · exact mx445C_29_45
  · have hkcs : kc = 15 ∨ kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_31_15
    · exact mx445C_31_31
    · exact mx445C_31_47
  · have hkcs : kc = 1 ∨ kc = 17 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445C_33_1
    · exact mx445C_33_17
  · have hkcs : kc = 3 ∨ kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_35_3
    · exact mx445C_35_19
    · exact mx445C_35_35
  · have hkcs : kc = 5 ∨ kc = 21 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_37_5
    · exact mx445C_37_21
    · exact mx445C_37_37
  · have hkcs : kc = 7 ∨ kc = 23 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445C_39_7
    · exact mx445C_39_23
  · have hkcs : kc = 9 ∨ kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_41_9
    · exact mx445C_41_25
    · exact mx445C_41_41
  · have hkcs : kc = 11 ∨ kc = 27 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_43_11
    · exact mx445C_43_27
    · exact mx445C_43_43
  · have hkcs : kc = 13 ∨ kc = 29 := by omega
    rcases hkcs with rfl | rfl
    · exact mx445C_45_13
    · exact mx445C_45_29
  · have hkcs : kc = 15 ∨ kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact mx445C_47_15
    · exact mx445C_47_31
    · exact mx445C_47_47

private theorem productRep_pos_mx {n : Nat} (h : ProductRep n) : 0 < n := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := h
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos hx) (Nat.pow_pos hy)) (Nat.pow_pos hz)) (Nat.pow_pos hw)

theorem mask_mixed445_no_coprime_sum_hi (a b c : Nat)
    (ha : ProductRep a) (hb : ProductRep b) (hc : ProductRep5 c)
    (hlo : 1125899906842624 ≤ c) (hhi : c < 2251799813685248) (hodd : c % 2 = 1)
    (hg : a.gcd b = 1) : a + b ≠ c := by
  have hc5 := m51complete c hc hhi
  rcases covered5_cases hc5 with ⟨h32, _⟩ | ⟨_, hcmem⟩
  · omega
  · exact mixed445_no_coprime_sum (LO := 1125899906842624) (HI := 2251799813685248) (by decide)
      m50E m50O d51E d51O m50EmRev d51EmRev mx445C
      m50hEmRev d51hEmRev m50complete d51complete
      mx445AAll mx445BAll mx445CAll
      ha hb (productRep_pos_mx ha) (productRep_pos_mx hb)
      (mx445C_of_m51O c hodd hlo hcmem) hodd hhi hg
end JSP000780.Finite
