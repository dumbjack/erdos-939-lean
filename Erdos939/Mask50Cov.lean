module
public import Erdos939.Mask50CovX0Y0
public import Erdos939.Mask50CovX1Y0
public import Erdos939.Mask50CovX1Y1
public import Erdos939.Mask50CovX1Y2
public import Erdos939.Mask50CovX1Y3
public import Erdos939.Mask50CovX1Y4
public import Erdos939.Mask50CovX1Y5
public import Erdos939.Mask50CovX1Y6
public import Erdos939.Mask50CovX2Y0
public import Erdos939.Mask50CovX2Y1
public import Erdos939.Mask50CovX2Y2
public import Erdos939.Mask50CovX2Y3
public import Erdos939.Mask50CovX2Y4
public import Erdos939.Mask50CovX3Y0
public import Erdos939.Mask50CovX3Y1
public import Erdos939.Mask50CovX3Y2
public import Erdos939.Mask50CovX3Y3
public import Erdos939.Mask50Cov0
public import Erdos939.Mask50Cov1
public import Erdos939.Mask50Cov2
public import Erdos939.Mask50Cov3
public import Erdos939.Mask50Cov4
public import Erdos939.Mask50Cov5
public import Erdos939.Mask50Cov6
public import Erdos939.Mask50Cov7
public import Erdos939.Mask50Cov8
public import Erdos939.Mask50Cov9
public import Erdos939.Mask50Cov10
public import Erdos939.Mask50Cov11
public import Erdos939.Mask50Cov12
public import Erdos939.Mask50Cov13
public import Erdos939.Mask50Cov14
public import Erdos939.Mask50Cov15
public import Erdos939.Mask50Cov16
public import Erdos939.Mask50Cov17
public import Erdos939.Mask50Cov18
public import Erdos939.Mask50Cov19
public import Erdos939.Mask50Cov20
public import Erdos939.Mask50Cov21
public import Erdos939.Mask50Cov22
public import Erdos939.Mask50Cov23
public import Erdos939.Mask50Cov24
public import Erdos939.Mask50Cov25
public import Erdos939.Mask50Cov26
public import Erdos939.Mask50Cov27
public import Erdos939.Mask50Cov28
public import Erdos939.Mask50Cov29
public import Erdos939.Mask50Cov30
public import Erdos939.Mask50Cov31
public import Erdos939.Mask50Cov32
public import Erdos939.Mask50Cov33
public import Erdos939.Mask50Cov34
public import Erdos939.Mask50Cov35
public import Erdos939.Mask50Cov36
public import Erdos939.Mask50Cov37
public import Erdos939.Mask50Cov38
public import Erdos939.Mask50Cov39
public import Erdos939.Mask50Cov40
public import Erdos939.Mask50Cov41
public import Erdos939.Mask50Cov42

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50covX0 : ∀ y, y ≤ 1023 → (fastXY 1125899906842624 322 141 0 y).all (covered48 m50E m50O) = true := by
  intro y hy
  exact List.all_eq_true.mp m50cX0Y0 y (List.mem_range'_1.mpr (by omega))

theorem m50covX1 : ∀ y, y ≤ 1023 → (fastXY 1125899906842624 322 141 1 y).all (covered48 m50E m50O) = true := by
  intro y hy
  by_cases h0 : y < 4
  · exact List.all_eq_true.mp m50cX1Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 22
  · exact List.all_eq_true.mp m50cX1Y1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 151
  · exact List.all_eq_true.mp m50cX1Y2 y (List.mem_range'_1.mpr (by omega))
  by_cases h3 : y < 407
  · exact List.all_eq_true.mp m50cX1Y3 y (List.mem_range'_1.mpr (by omega))
  by_cases h4 : y < 663
  · exact List.all_eq_true.mp m50cX1Y4 y (List.mem_range'_1.mpr (by omega))
  by_cases h5 : y < 919
  · exact List.all_eq_true.mp m50cX1Y5 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m50cX1Y6 y (List.mem_range'_1.mpr (by omega))

theorem m50covX2 : ∀ y, y ≤ 1023 → (fastXY 1125899906842624 322 141 2 y).all (covered48 m50E m50O) = true := by
  intro y hy
  by_cases h0 : y < 15
  · exact List.all_eq_true.mp m50cX2Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 271
  · exact List.all_eq_true.mp m50cX2Y1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 527
  · exact List.all_eq_true.mp m50cX2Y2 y (List.mem_range'_1.mpr (by omega))
  by_cases h3 : y < 783
  · exact List.all_eq_true.mp m50cX2Y3 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m50cX2Y4 y (List.mem_range'_1.mpr (by omega))

theorem m50covX3 : ∀ y, y ≤ 1023 → (fastXY 1125899906842624 322 141 3 y).all (covered48 m50E m50O) = true := by
  intro y hy
  by_cases h0 : y < 54
  · exact List.all_eq_true.mp m50cX3Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 310
  · exact List.all_eq_true.mp m50cX3Y1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 566
  · exact List.all_eq_true.mp m50cX3Y2 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m50cX3Y3 y (List.mem_range'_1.mpr (by omega))

theorem m50small : ∀ x, x < 4 → x ≤ 5792 → ∀ y, y ≤ 1023 → (fastXY 1125899906842624 322 141 x y).all (covered48 m50E m50O) = true := by
  intro x ht hx y hy
  by_cases h0 : x = 0
  · subst h0; exact m50covX0 y hy
  by_cases h1 : x = 1
  · subst h1; exact m50covX1 y hy
  by_cases h2 : x = 2
  · subst h2; exact m50covX2 y hy
  have hlast : x = 3 := by omega
  subst hlast; exact m50covX3 y hy

theorem m50large : ∀ x, 4 ≤ x → x ≤ 5792 → (fastAt 1125899906842624 1023 322 141 x).all (covered48 m50E m50O) = true := by
  intro x ht hx
  by_cases h0 : x < 5
  · exact List.all_eq_true.mp m50c0 x (List.mem_range'_1.mpr (by omega))
  by_cases h1 : x < 6
  · exact List.all_eq_true.mp m50c1 x (List.mem_range'_1.mpr (by omega))
  by_cases h2 : x < 7
  · exact List.all_eq_true.mp m50c2 x (List.mem_range'_1.mpr (by omega))
  by_cases h3 : x < 8
  · exact List.all_eq_true.mp m50c3 x (List.mem_range'_1.mpr (by omega))
  by_cases h4 : x < 10
  · exact List.all_eq_true.mp m50c4 x (List.mem_range'_1.mpr (by omega))
  by_cases h5 : x < 12
  · exact List.all_eq_true.mp m50c5 x (List.mem_range'_1.mpr (by omega))
  by_cases h6 : x < 15
  · exact List.all_eq_true.mp m50c6 x (List.mem_range'_1.mpr (by omega))
  by_cases h7 : x < 18
  · exact List.all_eq_true.mp m50c7 x (List.mem_range'_1.mpr (by omega))
  by_cases h8 : x < 22
  · exact List.all_eq_true.mp m50c8 x (List.mem_range'_1.mpr (by omega))
  by_cases h9 : x < 27
  · exact List.all_eq_true.mp m50c9 x (List.mem_range'_1.mpr (by omega))
  by_cases h10 : x < 33
  · exact List.all_eq_true.mp m50c10 x (List.mem_range'_1.mpr (by omega))
  by_cases h11 : x < 41
  · exact List.all_eq_true.mp m50c11 x (List.mem_range'_1.mpr (by omega))
  by_cases h12 : x < 51
  · exact List.all_eq_true.mp m50c12 x (List.mem_range'_1.mpr (by omega))
  by_cases h13 : x < 64
  · exact List.all_eq_true.mp m50c13 x (List.mem_range'_1.mpr (by omega))
  by_cases h14 : x < 81
  · exact List.all_eq_true.mp m50c14 x (List.mem_range'_1.mpr (by omega))
  by_cases h15 : x < 103
  · exact List.all_eq_true.mp m50c15 x (List.mem_range'_1.mpr (by omega))
  by_cases h16 : x < 131
  · exact List.all_eq_true.mp m50c16 x (List.mem_range'_1.mpr (by omega))
  by_cases h17 : x < 168
  · exact List.all_eq_true.mp m50c17 x (List.mem_range'_1.mpr (by omega))
  by_cases h18 : x < 216
  · exact List.all_eq_true.mp m50c18 x (List.mem_range'_1.mpr (by omega))
  by_cases h19 : x < 281
  · exact List.all_eq_true.mp m50c19 x (List.mem_range'_1.mpr (by omega))
  by_cases h20 : x < 371
  · exact List.all_eq_true.mp m50c20 x (List.mem_range'_1.mpr (by omega))
  by_cases h21 : x < 496
  · exact List.all_eq_true.mp m50c21 x (List.mem_range'_1.mpr (by omega))
  by_cases h22 : x < 678
  · exact List.all_eq_true.mp m50c22 x (List.mem_range'_1.mpr (by omega))
  by_cases h23 : x < 934
  · exact List.all_eq_true.mp m50c23 x (List.mem_range'_1.mpr (by omega))
  by_cases h24 : x < 1190
  · exact List.all_eq_true.mp m50c24 x (List.mem_range'_1.mpr (by omega))
  by_cases h25 : x < 1446
  · exact List.all_eq_true.mp m50c25 x (List.mem_range'_1.mpr (by omega))
  by_cases h26 : x < 1702
  · exact List.all_eq_true.mp m50c26 x (List.mem_range'_1.mpr (by omega))
  by_cases h27 : x < 1958
  · exact List.all_eq_true.mp m50c27 x (List.mem_range'_1.mpr (by omega))
  by_cases h28 : x < 2214
  · exact List.all_eq_true.mp m50c28 x (List.mem_range'_1.mpr (by omega))
  by_cases h29 : x < 2470
  · exact List.all_eq_true.mp m50c29 x (List.mem_range'_1.mpr (by omega))
  by_cases h30 : x < 2726
  · exact List.all_eq_true.mp m50c30 x (List.mem_range'_1.mpr (by omega))
  by_cases h31 : x < 2982
  · exact List.all_eq_true.mp m50c31 x (List.mem_range'_1.mpr (by omega))
  by_cases h32 : x < 3238
  · exact List.all_eq_true.mp m50c32 x (List.mem_range'_1.mpr (by omega))
  by_cases h33 : x < 3494
  · exact List.all_eq_true.mp m50c33 x (List.mem_range'_1.mpr (by omega))
  by_cases h34 : x < 3750
  · exact List.all_eq_true.mp m50c34 x (List.mem_range'_1.mpr (by omega))
  by_cases h35 : x < 4006
  · exact List.all_eq_true.mp m50c35 x (List.mem_range'_1.mpr (by omega))
  by_cases h36 : x < 4262
  · exact List.all_eq_true.mp m50c36 x (List.mem_range'_1.mpr (by omega))
  by_cases h37 : x < 4518
  · exact List.all_eq_true.mp m50c37 x (List.mem_range'_1.mpr (by omega))
  by_cases h38 : x < 4774
  · exact List.all_eq_true.mp m50c38 x (List.mem_range'_1.mpr (by omega))
  by_cases h39 : x < 5030
  · exact List.all_eq_true.mp m50c39 x (List.mem_range'_1.mpr (by omega))
  by_cases h40 : x < 5286
  · exact List.all_eq_true.mp m50c40 x (List.mem_range'_1.mpr (by omega))
  by_cases h41 : x < 5542
  · exact List.all_eq_true.mp m50c41 x (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m50c42 x (List.mem_range'_1.mpr (by omega))

theorem m50complete : ∀ n, ProductRep n → n < 1125899906842624 → covered48 m50E m50O n = true :=
  fast_cover48_split (T := 4) (B4 := 5792) (by decide) (by decide) (by decide) (by decide) m50small m50large
end JSP000780.Finite
