module
public import Erdos939.Mask42Scan1
public import Erdos939.Mask42Scan3
public import Erdos939.Mask42Scan5
public import Erdos939.Mask42Scan7
public import Erdos939.Mask42Scan9
public import Erdos939.Mask42Scan11
public import Erdos939.Mask42Scan13
public import Erdos939.Mask42Scan15
public import Erdos939.Mask42CovX0Y0
public import Erdos939.Mask42CovX0Y1
public import Erdos939.Mask42CovX0Y2
public import Erdos939.Mask42CovX1Y0
public import Erdos939.Mask42CovX1Y1
public import Erdos939.Mask42CovX1Y2
public import Erdos939.Mask42CovX1Y3
public import Erdos939.Mask42CovX1Y4
public import Erdos939.Mask42CovX1Y5
public import Erdos939.Mask42CovX1Y6
public import Erdos939.Mask42CovX1Y7
public import Erdos939.Mask42CovX1Y8
public import Erdos939.Mask42CovX2Y0
public import Erdos939.Mask42CovX2Y1
public import Erdos939.Mask42CovX2Y2
public import Erdos939.Mask42CovX2Y3
public import Erdos939.Mask42CovX2Y4
public import Erdos939.Mask42CovX2Y5
public import Erdos939.Mask42CovX3Y0
public import Erdos939.Mask42CovX3Y1
public import Erdos939.Mask42CovX3Y2
public import Erdos939.Mask42CovX3Y3
public import Erdos939.Mask42CovX3Y4
public import Erdos939.Mask42Cov0
public import Erdos939.Mask42Cov1
public import Erdos939.Mask42Cov2
public import Erdos939.Mask42Cov3
public import Erdos939.Mask42Cov4
public import Erdos939.Mask42Cov5
public import Erdos939.Mask42Cov6
public import Erdos939.Mask42Cov7
public import Erdos939.Mask42Cov8
public import Erdos939.Mask42Cov9
public import Erdos939.Mask42Cov10
public import Erdos939.Mask42Cov11
public import Erdos939.Mask42Cov12
public import Erdos939.Mask42Cov13
public import Erdos939.Mask42Cov14
public import Erdos939.Mask42Cov15
public import Erdos939.Mask42Cov16
public import Erdos939.Mask42Cov17
public import Erdos939.Mask42Cov18
public import Erdos939.Mask42Cov19
public import Erdos939.Mask42Cov20
public import Erdos939.Mask42Cov21
public import Erdos939.Mask42Cov22
public import Erdos939.Mask42Cov23
public import Erdos939.Mask42Cov24
public import Erdos939.Mask42Cov25
public import Erdos939.Mask42Cov26
public import Erdos939.Mask42Cov27
public import Erdos939.Mask42Cov28
public import Erdos939.Mask42Cov29
public import Erdos939.Mask42Cov30
public import Erdos939.Mask42Cov31
public import Erdos939.Mask42Cov32
public import Erdos939.Mask42Cov33
public import Erdos939.Mask42Cov34
public import Erdos939.Mask42Cov35
public import Erdos939.Mask42Cov36
public import Erdos939.Mask42Cov37
public import Erdos939.Triangle

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

theorem m42sAll : ∀ r, r < 16 → r % 2 = 1 → sumRows m42ev (m42O r).values (m42O (16-r)).values = true := by
  intro r hr ho
  by_cases h1 : r = 1
  · subst r; exact m42s1
  by_cases h3 : r = 3
  · subst r; exact m42s3
  by_cases h5 : r = 5
  · subst r; exact m42s5
  by_cases h7 : r = 7
  · subst r; exact m42s7
  by_cases h9 : r = 9
  · subst r; exact m42s9
  by_cases h11 : r = 11
  · subst r; exact m42s11
  by_cases h13 : r = 13
  · subst r; exact m42s13
  have h15 : r = 15 := by omega
  subst r; exact m42s15

theorem m42dAll : ∀ r, r < 16 → r % 2 = 1 → diffRows m42ev (m42O r).values (m42O r).values = true := by
  intro r hr ho
  by_cases h1 : r = 1
  · subst r; exact m42d1
  by_cases h3 : r = 3
  · subst r; exact m42d3
  by_cases h5 : r = 5
  · subst r; exact m42d5
  by_cases h7 : r = 7
  · subst r; exact m42d7
  by_cases h9 : r = 9
  · subst r; exact m42d9
  by_cases h11 : r = 11
  · subst r; exact m42d11
  by_cases h13 : r = 13
  · subst r; exact m42d13
  have h15 : r = 15 := by omega
  subst r; exact m42d15

theorem m42covX0 : ∀ y, y ≤ 337 → (fastXY 4398046511104 127 63 0 y).all (covered m42ev m42O) = true := by
  intro y hy
  by_cases h0 : y < 128
  · exact List.all_eq_true.mp m42cX0Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 256
  · exact List.all_eq_true.mp m42cX0Y1 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m42cX0Y2 y (List.mem_range'_1.mpr (by omega))

theorem m42covX1 : ∀ y, y ≤ 337 → (fastXY 4398046511104 127 63 1 y).all (covered m42ev m42O) = true := by
  intro y hy
  by_cases h0 : y < 1
  · exact List.all_eq_true.mp m42cX1Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 2
  · exact List.all_eq_true.mp m42cX1Y1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 4
  · exact List.all_eq_true.mp m42cX1Y2 y (List.mem_range'_1.mpr (by omega))
  by_cases h3 : y < 9
  · exact List.all_eq_true.mp m42cX1Y3 y (List.mem_range'_1.mpr (by omega))
  by_cases h4 : y < 21
  · exact List.all_eq_true.mp m42cX1Y4 y (List.mem_range'_1.mpr (by omega))
  by_cases h5 : y < 56
  · exact List.all_eq_true.mp m42cX1Y5 y (List.mem_range'_1.mpr (by omega))
  by_cases h6 : y < 184
  · exact List.all_eq_true.mp m42cX1Y6 y (List.mem_range'_1.mpr (by omega))
  by_cases h7 : y < 312
  · exact List.all_eq_true.mp m42cX1Y7 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m42cX1Y8 y (List.mem_range'_1.mpr (by omega))

theorem m42covX2 : ∀ y, y ≤ 337 → (fastXY 4398046511104 127 63 2 y).all (covered m42ev m42O) = true := by
  intro y hy
  by_cases h0 : y < 3
  · exact List.all_eq_true.mp m42cX2Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 12
  · exact List.all_eq_true.mp m42cX2Y1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 78
  · exact List.all_eq_true.mp m42cX2Y2 y (List.mem_range'_1.mpr (by omega))
  by_cases h3 : y < 206
  · exact List.all_eq_true.mp m42cX2Y3 y (List.mem_range'_1.mpr (by omega))
  by_cases h4 : y < 334
  · exact List.all_eq_true.mp m42cX2Y4 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m42cX2Y5 y (List.mem_range'_1.mpr (by omega))

theorem m42covX3 : ∀ y, y ≤ 337 → (fastXY 4398046511104 127 63 3 y).all (covered m42ev m42O) = true := by
  intro y hy
  by_cases h0 : y < 5
  · exact List.all_eq_true.mp m42cX3Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 54
  · exact List.all_eq_true.mp m42cX3Y1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 182
  · exact List.all_eq_true.mp m42cX3Y2 y (List.mem_range'_1.mpr (by omega))
  by_cases h3 : y < 310
  · exact List.all_eq_true.mp m42cX3Y3 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m42cX3Y4 y (List.mem_range'_1.mpr (by omega))

theorem m42small : ∀ x, x < 4 → x ≤ 1448 → ∀ y, y ≤ 337 → (fastXY 4398046511104 127 63 x y).all (covered m42ev m42O) = true := by
  intro x ht hx y hy
  by_cases h0 : x = 0
  · subst x; exact m42covX0 y hy
  by_cases h1 : x = 1
  · subst x; exact m42covX1 y hy
  by_cases h2 : x = 2
  · subst x; exact m42covX2 y hy
  have hlast : x = 3 := by omega
  subst x; exact m42covX3 y hy

theorem m42large : ∀ x, 4 ≤ x → x ≤ 1448 → (fastAt 4398046511104 337 127 63 x).all (covered m42ev m42O) = true := by
  intro x ht hx
  by_cases h0 : x < 5
  · exact List.all_eq_true.mp m42c0 x (List.mem_range'_1.mpr (by omega))
  by_cases h1 : x < 6
  · exact List.all_eq_true.mp m42c1 x (List.mem_range'_1.mpr (by omega))
  by_cases h2 : x < 7
  · exact List.all_eq_true.mp m42c2 x (List.mem_range'_1.mpr (by omega))
  by_cases h3 : x < 8
  · exact List.all_eq_true.mp m42c3 x (List.mem_range'_1.mpr (by omega))
  by_cases h4 : x < 9
  · exact List.all_eq_true.mp m42c4 x (List.mem_range'_1.mpr (by omega))
  by_cases h5 : x < 10
  · exact List.all_eq_true.mp m42c5 x (List.mem_range'_1.mpr (by omega))
  by_cases h6 : x < 11
  · exact List.all_eq_true.mp m42c6 x (List.mem_range'_1.mpr (by omega))
  by_cases h7 : x < 12
  · exact List.all_eq_true.mp m42c7 x (List.mem_range'_1.mpr (by omega))
  by_cases h8 : x < 13
  · exact List.all_eq_true.mp m42c8 x (List.mem_range'_1.mpr (by omega))
  by_cases h9 : x < 15
  · exact List.all_eq_true.mp m42c9 x (List.mem_range'_1.mpr (by omega))
  by_cases h10 : x < 17
  · exact List.all_eq_true.mp m42c10 x (List.mem_range'_1.mpr (by omega))
  by_cases h11 : x < 19
  · exact List.all_eq_true.mp m42c11 x (List.mem_range'_1.mpr (by omega))
  by_cases h12 : x < 22
  · exact List.all_eq_true.mp m42c12 x (List.mem_range'_1.mpr (by omega))
  by_cases h13 : x < 25
  · exact List.all_eq_true.mp m42c13 x (List.mem_range'_1.mpr (by omega))
  by_cases h14 : x < 29
  · exact List.all_eq_true.mp m42c14 x (List.mem_range'_1.mpr (by omega))
  by_cases h15 : x < 33
  · exact List.all_eq_true.mp m42c15 x (List.mem_range'_1.mpr (by omega))
  by_cases h16 : x < 38
  · exact List.all_eq_true.mp m42c16 x (List.mem_range'_1.mpr (by omega))
  by_cases h17 : x < 44
  · exact List.all_eq_true.mp m42c17 x (List.mem_range'_1.mpr (by omega))
  by_cases h18 : x < 51
  · exact List.all_eq_true.mp m42c18 x (List.mem_range'_1.mpr (by omega))
  by_cases h19 : x < 60
  · exact List.all_eq_true.mp m42c19 x (List.mem_range'_1.mpr (by omega))
  by_cases h20 : x < 71
  · exact List.all_eq_true.mp m42c20 x (List.mem_range'_1.mpr (by omega))
  by_cases h21 : x < 84
  · exact List.all_eq_true.mp m42c21 x (List.mem_range'_1.mpr (by omega))
  by_cases h22 : x < 101
  · exact List.all_eq_true.mp m42c22 x (List.mem_range'_1.mpr (by omega))
  by_cases h23 : x < 121
  · exact List.all_eq_true.mp m42c23 x (List.mem_range'_1.mpr (by omega))
  by_cases h24 : x < 147
  · exact List.all_eq_true.mp m42c24 x (List.mem_range'_1.mpr (by omega))
  by_cases h25 : x < 179
  · exact List.all_eq_true.mp m42c25 x (List.mem_range'_1.mpr (by omega))
  by_cases h26 : x < 223
  · exact List.all_eq_true.mp m42c26 x (List.mem_range'_1.mpr (by omega))
  by_cases h27 : x < 285
  · exact List.all_eq_true.mp m42c27 x (List.mem_range'_1.mpr (by omega))
  by_cases h28 : x < 365
  · exact List.all_eq_true.mp m42c28 x (List.mem_range'_1.mpr (by omega))
  by_cases h29 : x < 475
  · exact List.all_eq_true.mp m42c29 x (List.mem_range'_1.mpr (by omega))
  by_cases h30 : x < 603
  · exact List.all_eq_true.mp m42c30 x (List.mem_range'_1.mpr (by omega))
  by_cases h31 : x < 731
  · exact List.all_eq_true.mp m42c31 x (List.mem_range'_1.mpr (by omega))
  by_cases h32 : x < 859
  · exact List.all_eq_true.mp m42c32 x (List.mem_range'_1.mpr (by omega))
  by_cases h33 : x < 987
  · exact List.all_eq_true.mp m42c33 x (List.mem_range'_1.mpr (by omega))
  by_cases h34 : x < 1115
  · exact List.all_eq_true.mp m42c34 x (List.mem_range'_1.mpr (by omega))
  by_cases h35 : x < 1243
  · exact List.all_eq_true.mp m42c35 x (List.mem_range'_1.mpr (by omega))
  by_cases h36 : x < 1371
  · exact List.all_eq_true.mp m42c36 x (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m42c37 x (List.mem_range'_1.mpr (by omega))

theorem m42complete : ∀ n, ProductRep n → n < 4398046511104 → covered m42ev m42O n = true :=
  fast_cover_split (T:=4) (B4:=1448) (by decide) (by decide) (by decide) (by decide) m42small m42large

theorem mask_bounded_product_no_coprime_sum42 (a b c : Nat)
    (ha : ProductRep a) (hb : ProductRep b) (hc : ProductRep c)
    (hlt : c < 4398046511104) (hg : a.gcd b = 1) : a+b ≠ c := by
  intro he
  exact residue_no_coprime_sum m42ev m42O m42sAll m42dAll
    (m42complete a ha (by omega)) (m42complete b hb (by omega)) (m42complete c hc hlt)
    (productRep_pos ha) (productRep_pos hb) hg he
#print axioms mask_bounded_product_no_coprime_sum42

end JSP000780.Finite
