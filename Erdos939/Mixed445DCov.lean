module
public import Erdos939.Mixed445DCovX0Y0
public import Erdos939.Mixed445DCovX1Y0
public import Erdos939.Mixed445DCovX1Y1
public import Erdos939.Mixed445DCovX1Y2
public import Erdos939.Mixed445DCovX1Y3
public import Erdos939.Mixed445DCovX1Y4
public import Erdos939.Mixed445DCovX1Y5
public import Erdos939.Mixed445DCovX1Y6
public import Erdos939.Mixed445DCovX2Y0
public import Erdos939.Mixed445DCovX2Y1
public import Erdos939.Mixed445DCovX2Y2
public import Erdos939.Mixed445DCovX2Y3
public import Erdos939.Mixed445DCovX2Y4
public import Erdos939.Mixed445DCovX3Y0
public import Erdos939.Mixed445DCovX3Y1
public import Erdos939.Mixed445DCovX3Y2
public import Erdos939.Mixed445DCov0
public import Erdos939.Mixed445DCov1
public import Erdos939.Mixed445DCov2
public import Erdos939.Mixed445DCov3
public import Erdos939.Mixed445DCov4
public import Erdos939.Mixed445DCov5
public import Erdos939.Mixed445DCov6
public import Erdos939.Mixed445DCov7
public import Erdos939.Mixed445DCov8
public import Erdos939.Mixed445DCov9
public import Erdos939.Mixed445DCov10
public import Erdos939.Mixed445DCov11
public import Erdos939.Mixed445DCov12
public import Erdos939.Mixed445DCov13
public import Erdos939.Mixed445DCov14
public import Erdos939.Mixed445DCov15
public import Erdos939.Mixed445DCov16
public import Erdos939.Mixed445DCov17
public import Erdos939.Mixed445DCov18
public import Erdos939.Mixed445DCov19
public import Erdos939.Mixed445DCov20
public import Erdos939.Mixed445DCov21
public import Erdos939.Mixed445DCov22
public import Erdos939.Mixed445DCov23
public import Erdos939.Mixed445DCov24
public import Erdos939.Mixed445DCov25
public import Erdos939.Mixed445DCov26
public import Erdos939.Mixed445DCov27
public import Erdos939.Mixed445DCov28
public import Erdos939.Mixed445DCov29
public import Erdos939.Mixed445DCov30
public import Erdos939.Mixed445DCov31
public import Erdos939.Mixed445DCov32
public import Erdos939.Mixed445DCov33
public import Erdos939.Mixed445DCov34
public import Erdos939.Mixed445DCov35
public import Erdos939.Mixed445DCov36
public import Erdos939.Mixed445DCov37
public import Erdos939.Mixed445DCov38
public import Erdos939.Mixed445DCov39
public import Erdos939.Mixed445DCov40
public import Erdos939.Mixed445DCov41

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem d51covX0 : ∀ y, y ≤ 1176 → (fastXY 2251799813685248 362 156 0 y).all (covered48Hi 1125899906842624 d51E d51O) = true := by
  intro y hy
  exact List.all_eq_true.mp d51cX0Y0 y (List.mem_range'_1.mpr (by omega))

theorem d51covX1 : ∀ y, y ≤ 1176 → (fastXY 2251799813685248 362 156 1 y).all (covered48Hi 1125899906842624 d51E d51O) = true := by
  intro y hy
  by_cases h0 : y < 9
  · exact List.all_eq_true.mp d51cX1Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 116
  · exact List.all_eq_true.mp d51cX1Y1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 372
  · exact List.all_eq_true.mp d51cX1Y2 y (List.mem_range'_1.mpr (by omega))
  by_cases h3 : y < 628
  · exact List.all_eq_true.mp d51cX1Y3 y (List.mem_range'_1.mpr (by omega))
  by_cases h4 : y < 884
  · exact List.all_eq_true.mp d51cX1Y4 y (List.mem_range'_1.mpr (by omega))
  by_cases h5 : y < 1140
  · exact List.all_eq_true.mp d51cX1Y5 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp d51cX1Y6 y (List.mem_range'_1.mpr (by omega))

theorem d51covX2 : ∀ y, y ≤ 1176 → (fastXY 2251799813685248 362 156 2 y).all (covered48Hi 1125899906842624 d51E d51O) = true := by
  intro y hy
  by_cases h0 : y < 56
  · exact List.all_eq_true.mp d51cX2Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 312
  · exact List.all_eq_true.mp d51cX2Y1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 568
  · exact List.all_eq_true.mp d51cX2Y2 y (List.mem_range'_1.mpr (by omega))
  by_cases h3 : y < 824
  · exact List.all_eq_true.mp d51cX2Y3 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp d51cX2Y4 y (List.mem_range'_1.mpr (by omega))

theorem d51covX3 : ∀ y, y ≤ 1176 → (fastXY 2251799813685248 362 156 3 y).all (covered48Hi 1125899906842624 d51E d51O) = true := by
  intro y hy
  by_cases h0 : y < 256
  · exact List.all_eq_true.mp d51cX3Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 512
  · exact List.all_eq_true.mp d51cX3Y1 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp d51cX3Y2 y (List.mem_range'_1.mpr (by omega))

theorem d51small : ∀ x, x < 4 → x ≤ 6888 → ∀ y, y ≤ 1176 → (fastXY 2251799813685248 362 156 x y).all (covered48Hi 1125899906842624 d51E d51O) = true := by
  intro x ht hx y hy
  by_cases h0 : x = 0
  · subst h0; exact d51covX0 y hy
  by_cases h1 : x = 1
  · subst h1; exact d51covX1 y hy
  by_cases h2 : x = 2
  · subst h2; exact d51covX2 y hy
  have hlast : x = 3 := by omega
  subst hlast; exact d51covX3 y hy

theorem d51large : ∀ x, 4 ≤ x → x ≤ 6888 → (fastAt 2251799813685248 1176 362 156 x).all (covered48Hi 1125899906842624 d51E d51O) = true := by
  intro x ht hx
  by_cases h0 : x < 5
  · exact List.all_eq_true.mp d51c0 x (List.mem_range'_1.mpr (by omega))
  by_cases h1 : x < 6
  · exact List.all_eq_true.mp d51c1 x (List.mem_range'_1.mpr (by omega))
  by_cases h2 : x < 8
  · exact List.all_eq_true.mp d51c2 x (List.mem_range'_1.mpr (by omega))
  by_cases h3 : x < 10
  · exact List.all_eq_true.mp d51c3 x (List.mem_range'_1.mpr (by omega))
  by_cases h4 : x < 13
  · exact List.all_eq_true.mp d51c4 x (List.mem_range'_1.mpr (by omega))
  by_cases h5 : x < 17
  · exact List.all_eq_true.mp d51c5 x (List.mem_range'_1.mpr (by omega))
  by_cases h6 : x < 23
  · exact List.all_eq_true.mp d51c6 x (List.mem_range'_1.mpr (by omega))
  by_cases h7 : x < 31
  · exact List.all_eq_true.mp d51c7 x (List.mem_range'_1.mpr (by omega))
  by_cases h8 : x < 42
  · exact List.all_eq_true.mp d51c8 x (List.mem_range'_1.mpr (by omega))
  by_cases h9 : x < 57
  · exact List.all_eq_true.mp d51c9 x (List.mem_range'_1.mpr (by omega))
  by_cases h10 : x < 78
  · exact List.all_eq_true.mp d51c10 x (List.mem_range'_1.mpr (by omega))
  by_cases h11 : x < 107
  · exact List.all_eq_true.mp d51c11 x (List.mem_range'_1.mpr (by omega))
  by_cases h12 : x < 148
  · exact List.all_eq_true.mp d51c12 x (List.mem_range'_1.mpr (by omega))
  by_cases h13 : x < 207
  · exact List.all_eq_true.mp d51c13 x (List.mem_range'_1.mpr (by omega))
  by_cases h14 : x < 293
  · exact List.all_eq_true.mp d51c14 x (List.mem_range'_1.mpr (by omega))
  by_cases h15 : x < 422
  · exact List.all_eq_true.mp d51c15 x (List.mem_range'_1.mpr (by omega))
  by_cases h16 : x < 624
  · exact List.all_eq_true.mp d51c16 x (List.mem_range'_1.mpr (by omega))
  by_cases h17 : x < 880
  · exact List.all_eq_true.mp d51c17 x (List.mem_range'_1.mpr (by omega))
  by_cases h18 : x < 1136
  · exact List.all_eq_true.mp d51c18 x (List.mem_range'_1.mpr (by omega))
  by_cases h19 : x < 1392
  · exact List.all_eq_true.mp d51c19 x (List.mem_range'_1.mpr (by omega))
  by_cases h20 : x < 1648
  · exact List.all_eq_true.mp d51c20 x (List.mem_range'_1.mpr (by omega))
  by_cases h21 : x < 1904
  · exact List.all_eq_true.mp d51c21 x (List.mem_range'_1.mpr (by omega))
  by_cases h22 : x < 2160
  · exact List.all_eq_true.mp d51c22 x (List.mem_range'_1.mpr (by omega))
  by_cases h23 : x < 2416
  · exact List.all_eq_true.mp d51c23 x (List.mem_range'_1.mpr (by omega))
  by_cases h24 : x < 2672
  · exact List.all_eq_true.mp d51c24 x (List.mem_range'_1.mpr (by omega))
  by_cases h25 : x < 2928
  · exact List.all_eq_true.mp d51c25 x (List.mem_range'_1.mpr (by omega))
  by_cases h26 : x < 3184
  · exact List.all_eq_true.mp d51c26 x (List.mem_range'_1.mpr (by omega))
  by_cases h27 : x < 3440
  · exact List.all_eq_true.mp d51c27 x (List.mem_range'_1.mpr (by omega))
  by_cases h28 : x < 3696
  · exact List.all_eq_true.mp d51c28 x (List.mem_range'_1.mpr (by omega))
  by_cases h29 : x < 3952
  · exact List.all_eq_true.mp d51c29 x (List.mem_range'_1.mpr (by omega))
  by_cases h30 : x < 4208
  · exact List.all_eq_true.mp d51c30 x (List.mem_range'_1.mpr (by omega))
  by_cases h31 : x < 4464
  · exact List.all_eq_true.mp d51c31 x (List.mem_range'_1.mpr (by omega))
  by_cases h32 : x < 4720
  · exact List.all_eq_true.mp d51c32 x (List.mem_range'_1.mpr (by omega))
  by_cases h33 : x < 4976
  · exact List.all_eq_true.mp d51c33 x (List.mem_range'_1.mpr (by omega))
  by_cases h34 : x < 5232
  · exact List.all_eq_true.mp d51c34 x (List.mem_range'_1.mpr (by omega))
  by_cases h35 : x < 5488
  · exact List.all_eq_true.mp d51c35 x (List.mem_range'_1.mpr (by omega))
  by_cases h36 : x < 5744
  · exact List.all_eq_true.mp d51c36 x (List.mem_range'_1.mpr (by omega))
  by_cases h37 : x < 6000
  · exact List.all_eq_true.mp d51c37 x (List.mem_range'_1.mpr (by omega))
  by_cases h38 : x < 6256
  · exact List.all_eq_true.mp d51c38 x (List.mem_range'_1.mpr (by omega))
  by_cases h39 : x < 6512
  · exact List.all_eq_true.mp d51c39 x (List.mem_range'_1.mpr (by omega))
  by_cases h40 : x < 6768
  · exact List.all_eq_true.mp d51c40 x (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp d51c41 x (List.mem_range'_1.mpr (by omega))

theorem d51complete : ∀ n, ProductRep n → 1125899906842624 ≤ n → n < 2251799813685248 → covered48 d51E d51O n = true :=
  fast_cover48_hi_split (T := 4) (B4 := 6888) (by decide) (by decide) (by decide) (by decide) d51small d51large
end JSP000780.Finite
