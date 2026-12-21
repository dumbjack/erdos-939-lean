module
public import Erdos939.Mask51Scan1
public import Erdos939.Mask51Scan3
public import Erdos939.Mask51Scan5
public import Erdos939.Mask51Scan7
public import Erdos939.Mask51Scan9
public import Erdos939.Mask51Scan11
public import Erdos939.Mask51Scan13
public import Erdos939.Mask51Scan15
public import Erdos939.Mask51Scan17
public import Erdos939.Mask51Scan19
public import Erdos939.Mask51Scan21
public import Erdos939.Mask51Scan23
public import Erdos939.Mask51Scan25
public import Erdos939.Mask51Scan27
public import Erdos939.Mask51Scan29
public import Erdos939.Mask51Scan31
public import Erdos939.Mask51CovX0Y0
public import Erdos939.Mask51CovX0Y1
public import Erdos939.Mask51CovX0Y2
public import Erdos939.Mask51CovX1Y0
public import Erdos939.Mask51CovX1Y1
public import Erdos939.Mask51CovX1Y2
public import Erdos939.Mask51CovX1Y3
public import Erdos939.Mask51CovX1Y4
public import Erdos939.Mask51CovX1Y5
public import Erdos939.Mask51CovX1Y6
public import Erdos939.Mask51CovX1Y7
public import Erdos939.Mask51CovX1Y8
public import Erdos939.Mask51CovX1Y9
public import Erdos939.Mask51CovX1Y10
public import Erdos939.Mask51CovX1Y11
public import Erdos939.Mask51CovX2Y0
public import Erdos939.Mask51CovX2Y1
public import Erdos939.Mask51CovX2Y2
public import Erdos939.Mask51CovX2Y3
public import Erdos939.Mask51CovX2Y4
public import Erdos939.Mask51CovX2Y5
public import Erdos939.Mask51CovX2Y6
public import Erdos939.Mask51CovX2Y7
public import Erdos939.Mask51CovX3Y0
public import Erdos939.Mask51CovX3Y1
public import Erdos939.Mask51CovX3Y2
public import Erdos939.Mask51CovX3Y3
public import Erdos939.Mask51CovX3Y4
public import Erdos939.Mask51CovX3Y5
public import Erdos939.Mask51Cov0
public import Erdos939.Mask51Cov1
public import Erdos939.Mask51Cov2
public import Erdos939.Mask51Cov3
public import Erdos939.Mask51Cov4
public import Erdos939.Mask51Cov5
public import Erdos939.Mask51Cov6
public import Erdos939.Mask51Cov7
public import Erdos939.Mask51Cov8
public import Erdos939.Mask51Cov9
public import Erdos939.Mask51Cov10
public import Erdos939.Mask51Cov11
public import Erdos939.Mask51Cov12
public import Erdos939.Mask51Cov13
public import Erdos939.Mask51Cov14
public import Erdos939.Mask51Cov15
public import Erdos939.Mask51Cov16
public import Erdos939.Mask51Cov17
public import Erdos939.Mask51Cov18
public import Erdos939.Mask51Cov19
public import Erdos939.Mask51Cov20
public import Erdos939.Mask51Cov21
public import Erdos939.Mask51Cov22
public import Erdos939.Mask51Cov23
public import Erdos939.Mask51Cov24
public import Erdos939.Mask51Cov25
public import Erdos939.Mask51Cov26
public import Erdos939.Mask51Cov27
public import Erdos939.Mask51Cov28
public import Erdos939.Mask51Cov29
public import Erdos939.Mask51Cov30
public import Erdos939.Mask51Cov31
public import Erdos939.Mask51Cov32
public import Erdos939.Mask51Cov33
public import Erdos939.Mask51Cov34

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

theorem m51sAll : ∀ r, r < 16 → r % 2 = 1 → sumRows m51ev (m51O r).values (m51O (32 - r)).values = true := by
  intro r hr ho
  by_cases h1 : r = 1
  · subst r; exact m51s1
  by_cases h3 : r = 3
  · subst r; exact m51s3
  by_cases h5 : r = 5
  · subst r; exact m51s5
  by_cases h7 : r = 7
  · subst r; exact m51s7
  by_cases h9 : r = 9
  · subst r; exact m51s9
  by_cases h11 : r = 11
  · subst r; exact m51s11
  by_cases h13 : r = 13
  · subst r; exact m51s13
  have h15 : r = 15 := by omega
  subst r; exact m51s15

theorem m51dAll : ∀ r, r < 32 → r % 2 = 1 → diffRows m51ev (m51O r).values (m51O r).values = true := by
  intro r hr ho
  by_cases h1 : r = 1
  · subst r; exact m51d1
  by_cases h3 : r = 3
  · subst r; exact m51d3
  by_cases h5 : r = 5
  · subst r; exact m51d5
  by_cases h7 : r = 7
  · subst r; exact m51d7
  by_cases h9 : r = 9
  · subst r; exact m51d9
  by_cases h11 : r = 11
  · subst r; exact m51d11
  by_cases h13 : r = 13
  · subst r; exact m51d13
  by_cases h15 : r = 15
  · subst r; exact m51d15
  by_cases h17 : r = 17
  · subst r; exact m51d17
  by_cases h19 : r = 19
  · subst r; exact m51d19
  by_cases h21 : r = 21
  · subst r; exact m51d21
  by_cases h23 : r = 23
  · subst r; exact m51d23
  by_cases h25 : r = 25
  · subst r; exact m51d25
  by_cases h27 : r = 27
  · subst r; exact m51d27
  by_cases h29 : r = 29
  · subst r; exact m51d29
  have h31 : r = 31 := by omega
  subst r; exact m51d31

theorem m51covX0 : ∀ y, y ≤ 362 → (fastXY5 2251799813685248 156 82 50 0 y).all (covered5 m51ev m51O) = true := by
  intro y hy
  by_cases h0 : y < 128
  · exact List.all_eq_true.mp m51cX0Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 256
  · exact List.all_eq_true.mp m51cX0Y1 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m51cX0Y2 y (List.mem_range'_1.mpr (by omega))

theorem m51covX1 : ∀ y, y ≤ 362 → (fastXY5 2251799813685248 156 82 50 1 y).all (covered5 m51ev m51O) = true := by
  intro y hy
  by_cases h0 : y < 1
  · exact List.all_eq_true.mp m51cX1Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 2
  · exact List.all_eq_true.mp m51cX1Y1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 3
  · exact List.all_eq_true.mp m51cX1Y2 y (List.mem_range'_1.mpr (by omega))
  by_cases h3 : y < 4
  · exact List.all_eq_true.mp m51cX1Y3 y (List.mem_range'_1.mpr (by omega))
  by_cases h4 : y < 6
  · exact List.all_eq_true.mp m51cX1Y4 y (List.mem_range'_1.mpr (by omega))
  by_cases h5 : y < 10
  · exact List.all_eq_true.mp m51cX1Y5 y (List.mem_range'_1.mpr (by omega))
  by_cases h6 : y < 18
  · exact List.all_eq_true.mp m51cX1Y6 y (List.mem_range'_1.mpr (by omega))
  by_cases h7 : y < 36
  · exact List.all_eq_true.mp m51cX1Y7 y (List.mem_range'_1.mpr (by omega))
  by_cases h8 : y < 94
  · exact List.all_eq_true.mp m51cX1Y8 y (List.mem_range'_1.mpr (by omega))
  by_cases h9 : y < 222
  · exact List.all_eq_true.mp m51cX1Y9 y (List.mem_range'_1.mpr (by omega))
  by_cases h10 : y < 350
  · exact List.all_eq_true.mp m51cX1Y10 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m51cX1Y11 y (List.mem_range'_1.mpr (by omega))

theorem m51covX2 : ∀ y, y ≤ 362 → (fastXY5 2251799813685248 156 82 50 2 y).all (covered5 m51ev m51O) = true := by
  intro y hy
  by_cases h0 : y < 1
  · exact List.all_eq_true.mp m51cX2Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 2
  · exact List.all_eq_true.mp m51cX2Y1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 4
  · exact List.all_eq_true.mp m51cX2Y2 y (List.mem_range'_1.mpr (by omega))
  by_cases h3 : y < 10
  · exact List.all_eq_true.mp m51cX2Y3 y (List.mem_range'_1.mpr (by omega))
  by_cases h4 : y < 39
  · exact List.all_eq_true.mp m51cX2Y4 y (List.mem_range'_1.mpr (by omega))
  by_cases h5 : y < 167
  · exact List.all_eq_true.mp m51cX2Y5 y (List.mem_range'_1.mpr (by omega))
  by_cases h6 : y < 295
  · exact List.all_eq_true.mp m51cX2Y6 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m51cX2Y7 y (List.mem_range'_1.mpr (by omega))

theorem m51covX3 : ∀ y, y ≤ 362 → (fastXY5 2251799813685248 156 82 50 3 y).all (covered5 m51ev m51O) = true := by
  intro y hy
  by_cases h0 : y < 2
  · exact List.all_eq_true.mp m51cX3Y0 y (List.mem_range'_1.mpr (by omega))
  by_cases h1 : y < 6
  · exact List.all_eq_true.mp m51cX3Y1 y (List.mem_range'_1.mpr (by omega))
  by_cases h2 : y < 45
  · exact List.all_eq_true.mp m51cX3Y2 y (List.mem_range'_1.mpr (by omega))
  by_cases h3 : y < 173
  · exact List.all_eq_true.mp m51cX3Y3 y (List.mem_range'_1.mpr (by omega))
  by_cases h4 : y < 301
  · exact List.all_eq_true.mp m51cX3Y4 y (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m51cX3Y5 y (List.mem_range'_1.mpr (by omega))

theorem m51small : ∀ x, x < 4 → x ≤ 1176 → ∀ y, y ≤ 362 → (fastXY5 2251799813685248 156 82 50 x y).all (covered5 m51ev m51O) = true := by
  intro x ht hx y hy
  by_cases h0 : x = 0
  · subst x; exact m51covX0 y hy
  by_cases h1 : x = 1
  · subst x; exact m51covX1 y hy
  by_cases h2 : x = 2
  · subst x; exact m51covX2 y hy
  have hlast : x = 3 := by omega
  subst x; exact m51covX3 y hy

theorem m51large : ∀ x, 4 ≤ x → x ≤ 1176 → (fastAt5 2251799813685248 362 156 82 50 x).all (covered5 m51ev m51O) = true := by
  intro x ht hx
  by_cases h0 : x < 5
  · exact List.all_eq_true.mp m51c0 x (List.mem_range'_1.mpr (by omega))
  by_cases h1 : x < 6
  · exact List.all_eq_true.mp m51c1 x (List.mem_range'_1.mpr (by omega))
  by_cases h2 : x < 7
  · exact List.all_eq_true.mp m51c2 x (List.mem_range'_1.mpr (by omega))
  by_cases h3 : x < 8
  · exact List.all_eq_true.mp m51c3 x (List.mem_range'_1.mpr (by omega))
  by_cases h4 : x < 9
  · exact List.all_eq_true.mp m51c4 x (List.mem_range'_1.mpr (by omega))
  by_cases h5 : x < 10
  · exact List.all_eq_true.mp m51c5 x (List.mem_range'_1.mpr (by omega))
  by_cases h6 : x < 11
  · exact List.all_eq_true.mp m51c6 x (List.mem_range'_1.mpr (by omega))
  by_cases h7 : x < 12
  · exact List.all_eq_true.mp m51c7 x (List.mem_range'_1.mpr (by omega))
  by_cases h8 : x < 13
  · exact List.all_eq_true.mp m51c8 x (List.mem_range'_1.mpr (by omega))
  by_cases h9 : x < 14
  · exact List.all_eq_true.mp m51c9 x (List.mem_range'_1.mpr (by omega))
  by_cases h10 : x < 15
  · exact List.all_eq_true.mp m51c10 x (List.mem_range'_1.mpr (by omega))
  by_cases h11 : x < 17
  · exact List.all_eq_true.mp m51c11 x (List.mem_range'_1.mpr (by omega))
  by_cases h12 : x < 19
  · exact List.all_eq_true.mp m51c12 x (List.mem_range'_1.mpr (by omega))
  by_cases h13 : x < 21
  · exact List.all_eq_true.mp m51c13 x (List.mem_range'_1.mpr (by omega))
  by_cases h14 : x < 24
  · exact List.all_eq_true.mp m51c14 x (List.mem_range'_1.mpr (by omega))
  by_cases h15 : x < 27
  · exact List.all_eq_true.mp m51c15 x (List.mem_range'_1.mpr (by omega))
  by_cases h16 : x < 31
  · exact List.all_eq_true.mp m51c16 x (List.mem_range'_1.mpr (by omega))
  by_cases h17 : x < 36
  · exact List.all_eq_true.mp m51c17 x (List.mem_range'_1.mpr (by omega))
  by_cases h18 : x < 42
  · exact List.all_eq_true.mp m51c18 x (List.mem_range'_1.mpr (by omega))
  by_cases h19 : x < 49
  · exact List.all_eq_true.mp m51c19 x (List.mem_range'_1.mpr (by omega))
  by_cases h20 : x < 58
  · exact List.all_eq_true.mp m51c20 x (List.mem_range'_1.mpr (by omega))
  by_cases h21 : x < 69
  · exact List.all_eq_true.mp m51c21 x (List.mem_range'_1.mpr (by omega))
  by_cases h22 : x < 84
  · exact List.all_eq_true.mp m51c22 x (List.mem_range'_1.mpr (by omega))
  by_cases h23 : x < 103
  · exact List.all_eq_true.mp m51c23 x (List.mem_range'_1.mpr (by omega))
  by_cases h24 : x < 128
  · exact List.all_eq_true.mp m51c24 x (List.mem_range'_1.mpr (by omega))
  by_cases h25 : x < 163
  · exact List.all_eq_true.mp m51c25 x (List.mem_range'_1.mpr (by omega))
  by_cases h26 : x < 220
  · exact List.all_eq_true.mp m51c26 x (List.mem_range'_1.mpr (by omega))
  by_cases h27 : x < 305
  · exact List.all_eq_true.mp m51c27 x (List.mem_range'_1.mpr (by omega))
  by_cases h28 : x < 433
  · exact List.all_eq_true.mp m51c28 x (List.mem_range'_1.mpr (by omega))
  by_cases h29 : x < 561
  · exact List.all_eq_true.mp m51c29 x (List.mem_range'_1.mpr (by omega))
  by_cases h30 : x < 689
  · exact List.all_eq_true.mp m51c30 x (List.mem_range'_1.mpr (by omega))
  by_cases h31 : x < 817
  · exact List.all_eq_true.mp m51c31 x (List.mem_range'_1.mpr (by omega))
  by_cases h32 : x < 945
  · exact List.all_eq_true.mp m51c32 x (List.mem_range'_1.mpr (by omega))
  by_cases h33 : x < 1073
  · exact List.all_eq_true.mp m51c33 x (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp m51c34 x (List.mem_range'_1.mpr (by omega))

theorem m51complete : ∀ n, ProductRep5 n → n < 2251799813685248 → covered5 m51ev m51O n = true :=
  fast5_cover_split (T := 4) (B5 := 1176) (B6 := 362) (B7 := 156) (B8 := 82) (B9 := 50)
    (by decide) (by decide) (by decide) (by decide) (by decide) m51small m51large

theorem mask_bounded_product5_no_coprime_sum51 (a b c : Nat)
    (ha : ProductRep5 a) (hb : ProductRep5 b) (hc : ProductRep5 c)
    (hlt : c < 2251799813685248) (hg : a.gcd b = 1) : a + b ≠ c := by
  intro he
  exact residue5_no_coprime_sum m51ev m51O m51sAll m51dAll
    (m51complete a ha (by omega)) (m51complete b hb (by omega)) (m51complete c hc hlt)
    (productRep5_pos ha) (productRep5_pos hb) hg he

end JSP000780.Finite
