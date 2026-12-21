module
public import Erdos939.Mask50EvOK
public import Erdos939.Mask50Cov
public import Erdos939.Mask50ScanS1_15
public import Erdos939.Mask50ScanS1_31
public import Erdos939.Mask50ScanS1_47
public import Erdos939.Mask50ScanS3_13
public import Erdos939.Mask50ScanS3_29
public import Erdos939.Mask50ScanS5_11
public import Erdos939.Mask50ScanS5_27
public import Erdos939.Mask50ScanS5_43
public import Erdos939.Mask50ScanS7_9
public import Erdos939.Mask50ScanS7_25
public import Erdos939.Mask50ScanS7_41
public import Erdos939.Mask50ScanS9_23
public import Erdos939.Mask50ScanS11_21
public import Erdos939.Mask50ScanS11_37
public import Erdos939.Mask50ScanS13_19
public import Erdos939.Mask50ScanS13_35
public import Erdos939.Mask50ScanS15_17
public import Erdos939.Mask50ScanS17_31
public import Erdos939.Mask50ScanS17_47
public import Erdos939.Mask50ScanS19_29
public import Erdos939.Mask50ScanS19_45
public import Erdos939.Mask50ScanS21_43
public import Erdos939.Mask50ScanS23_25
public import Erdos939.Mask50ScanS23_41
public import Erdos939.Mask50ScanS25_39
public import Erdos939.Mask50ScanS27_37
public import Erdos939.Mask50ScanS29_35
public import Erdos939.Mask50ScanS31_33
public import Erdos939.Mask50ScanS33_47
public import Erdos939.Mask50ScanS35_45
public import Erdos939.Mask50ScanS37_43
public import Erdos939.Mask50ScanS39_41
public import Erdos939.Mask50ScanD1_1
public import Erdos939.Mask50ScanD1_17
public import Erdos939.Mask50ScanD1_33
public import Erdos939.Mask50ScanD3_19
public import Erdos939.Mask50ScanD3_35
public import Erdos939.Mask50ScanD5_5
public import Erdos939.Mask50ScanD5_21
public import Erdos939.Mask50ScanD5_37
public import Erdos939.Mask50ScanD7_7
public import Erdos939.Mask50ScanD7_23
public import Erdos939.Mask50ScanD7_39
public import Erdos939.Mask50ScanD9_25
public import Erdos939.Mask50ScanD9_41
public import Erdos939.Mask50ScanD11_11
public import Erdos939.Mask50ScanD11_27
public import Erdos939.Mask50ScanD11_43
public import Erdos939.Mask50ScanD13_13
public import Erdos939.Mask50ScanD13_29
public import Erdos939.Mask50ScanD13_45
public import Erdos939.Mask50ScanD15_31
public import Erdos939.Mask50ScanD15_47
public import Erdos939.Mask50ScanD17_1
public import Erdos939.Mask50ScanD17_17
public import Erdos939.Mask50ScanD17_33
public import Erdos939.Mask50ScanD19_3
public import Erdos939.Mask50ScanD19_19
public import Erdos939.Mask50ScanD19_35
public import Erdos939.Mask50ScanD21_5
public import Erdos939.Mask50ScanD21_37
public import Erdos939.Mask50ScanD23_7
public import Erdos939.Mask50ScanD23_23
public import Erdos939.Mask50ScanD23_39
public import Erdos939.Mask50ScanD25_9
public import Erdos939.Mask50ScanD25_25
public import Erdos939.Mask50ScanD25_41
public import Erdos939.Mask50ScanD27_11
public import Erdos939.Mask50ScanD27_43
public import Erdos939.Mask50ScanD29_13
public import Erdos939.Mask50ScanD29_29
public import Erdos939.Mask50ScanD29_45
public import Erdos939.Mask50ScanD31_15
public import Erdos939.Mask50ScanD31_31
public import Erdos939.Mask50ScanD31_47
public import Erdos939.Mask50ScanD33_1
public import Erdos939.Mask50ScanD33_17
public import Erdos939.Mask50ScanD35_3
public import Erdos939.Mask50ScanD35_19
public import Erdos939.Mask50ScanD35_35
public import Erdos939.Mask50ScanD37_5
public import Erdos939.Mask50ScanD37_21
public import Erdos939.Mask50ScanD37_37
public import Erdos939.Mask50ScanD39_7
public import Erdos939.Mask50ScanD39_23
public import Erdos939.Mask50ScanD41_9
public import Erdos939.Mask50ScanD41_25
public import Erdos939.Mask50ScanD41_41
public import Erdos939.Mask50ScanD43_11
public import Erdos939.Mask50ScanD43_27
public import Erdos939.Mask50ScanD43_43
public import Erdos939.Mask50ScanD45_13
public import Erdos939.Mask50ScanD45_29
public import Erdos939.Mask50ScanD47_15
public import Erdos939.Mask50ScanD47_31
public import Erdos939.Mask50ScanD47_47

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


theorem m50sAll : ∀ ka kb, ka < 48 → kb < 48 → ka % 2 = 1 → kb % 2 = 1 →
    (ka + kb) % 16 = 0 → ¬ (ka % 3 = 0 ∧ kb % 3 = 0) → ka < kb →
    sumRows (m50Em ((ka + kb) % 3)) (m50O ka).values (m50O kb).values = true ∨
    sumRows (m50Em ((ka + kb) % 3)) (m50O kb).values (m50O ka).values = true := by
  intro ka kb hka hkb hoa hoc h16 hn3 hlt
  have hkas : ka = 1 ∨ ka = 3 ∨ ka = 5 ∨ ka = 7 ∨ ka = 9 ∨ ka = 11 ∨ ka = 13 ∨ ka = 15 ∨ ka = 17 ∨ ka = 19 ∨ ka = 21 ∨ ka = 23 ∨ ka = 25 ∨ ka = 27 ∨ ka = 29 ∨ ka = 31 ∨ ka = 33 ∨ ka = 35 ∨ ka = 37 ∨ ka = 39 := by omega
  rcases hkas with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hkbs : kb = 15 ∨ kb = 31 ∨ kb = 47 := by omega
    rcases hkbs with rfl | rfl | rfl
    · exact Or.inr m50s_15_1
    · exact Or.inr m50s_31_1
    · exact Or.inr m50s_47_1
  · have hkbs : kb = 13 ∨ kb = 29 := by omega
    rcases hkbs with rfl | rfl
    · exact Or.inr m50s_13_3
    · exact Or.inr m50s_29_3
  · have hkbs : kb = 11 ∨ kb = 27 ∨ kb = 43 := by omega
    rcases hkbs with rfl | rfl | rfl
    · exact Or.inr m50s_11_5
    · exact Or.inl m50s_5_27
    · exact Or.inr m50s_43_5
  · have hkbs : kb = 9 ∨ kb = 25 ∨ kb = 41 := by omega
    rcases hkbs with rfl | rfl | rfl
    · exact Or.inl m50s_7_9
    · exact Or.inl m50s_7_25
    · exact Or.inr m50s_41_7
  · have h1 : kb = 23 := by omega
    subst h1; exact Or.inr m50s_23_9
  · have hkbs : kb = 21 ∨ kb = 37 := by omega
    rcases hkbs with rfl | rfl
    · exact Or.inl m50s_11_21
    · exact Or.inr m50s_37_11
  · have hkbs : kb = 19 ∨ kb = 35 := by omega
    rcases hkbs with rfl | rfl
    · exact Or.inr m50s_19_13
    · exact Or.inr m50s_35_13
  · have h1 : kb = 17 := by omega
    subst h1; exact Or.inr m50s_17_15
  · have hkbs : kb = 31 ∨ kb = 47 := by omega
    rcases hkbs with rfl | rfl
    · exact Or.inl m50s_17_31
    · exact Or.inr m50s_47_17
  · have hkbs : kb = 29 ∨ kb = 45 := by omega
    rcases hkbs with rfl | rfl
    · exact Or.inl m50s_19_29
    · exact Or.inl m50s_19_45
  · have h1 : kb = 43 := by omega
    subst h1; exact Or.inr m50s_43_21
  · have hkbs : kb = 25 ∨ kb = 41 := by omega
    rcases hkbs with rfl | rfl
    · exact Or.inl m50s_23_25
    · exact Or.inr m50s_41_23
  · have h1 : kb = 39 := by omega
    subst h1; exact Or.inl m50s_25_39
  · have h1 : kb = 37 := by omega
    subst h1; exact Or.inr m50s_37_27
  · have h1 : kb = 35 := by omega
    subst h1; exact Or.inr m50s_35_29
  · have h1 : kb = 33 := by omega
    subst h1; exact Or.inl m50s_31_33
  · have h1 : kb = 47 := by omega
    subst h1; exact Or.inr m50s_47_33
  · have h1 : kb = 45 := by omega
    subst h1; exact Or.inl m50s_35_45
  · have h1 : kb = 43 := by omega
    subst h1; exact Or.inr m50s_43_37
  · have h1 : kb = 41 := by omega
    subst h1; exact Or.inr m50s_41_39

theorem m50dAll : ∀ ka kc, ka < 48 → kc < 48 → ka % 2 = 1 → kc % 2 = 1 →
    ka % 16 = kc % 16 → ¬ (ka % 3 = 0 ∧ kc % 3 = 0) →
    diffRows (m50Em ((kc + 48 - ka) % 3)) (m50O ka).values (m50O kc).values = true := by
  intro ka kc hka hkc hoa hoc h16 hn3
  have hkas : ka = 1 ∨ ka = 3 ∨ ka = 5 ∨ ka = 7 ∨ ka = 9 ∨ ka = 11 ∨ ka = 13 ∨ ka = 15 ∨ ka = 17 ∨ ka = 19 ∨ ka = 21 ∨ ka = 23 ∨ ka = 25 ∨ ka = 27 ∨ ka = 29 ∨ ka = 31 ∨ ka = 33 ∨ ka = 35 ∨ ka = 37 ∨ ka = 39 ∨ ka = 41 ∨ ka = 43 ∨ ka = 45 ∨ ka = 47 := by omega
  rcases hkas with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hkcs : kc = 1 ∨ kc = 17 ∨ kc = 33 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_1_1
    · exact m50d_1_17
    · exact m50d_1_33
  · have hkcs : kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl
    · exact m50d_3_19
    · exact m50d_3_35
  · have hkcs : kc = 5 ∨ kc = 21 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_5_5
    · exact m50d_5_21
    · exact m50d_5_37
  · have hkcs : kc = 7 ∨ kc = 23 ∨ kc = 39 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_7_7
    · exact m50d_7_23
    · exact m50d_7_39
  · have hkcs : kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl
    · exact m50d_9_25
    · exact m50d_9_41
  · have hkcs : kc = 11 ∨ kc = 27 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_11_11
    · exact m50d_11_27
    · exact m50d_11_43
  · have hkcs : kc = 13 ∨ kc = 29 ∨ kc = 45 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_13_13
    · exact m50d_13_29
    · exact m50d_13_45
  · have hkcs : kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl
    · exact m50d_15_31
    · exact m50d_15_47
  · have hkcs : kc = 1 ∨ kc = 17 ∨ kc = 33 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_17_1
    · exact m50d_17_17
    · exact m50d_17_33
  · have hkcs : kc = 3 ∨ kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_19_3
    · exact m50d_19_19
    · exact m50d_19_35
  · have hkcs : kc = 5 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl
    · exact m50d_21_5
    · exact m50d_21_37
  · have hkcs : kc = 7 ∨ kc = 23 ∨ kc = 39 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_23_7
    · exact m50d_23_23
    · exact m50d_23_39
  · have hkcs : kc = 9 ∨ kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_25_9
    · exact m50d_25_25
    · exact m50d_25_41
  · have hkcs : kc = 11 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl
    · exact m50d_27_11
    · exact m50d_27_43
  · have hkcs : kc = 13 ∨ kc = 29 ∨ kc = 45 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_29_13
    · exact m50d_29_29
    · exact m50d_29_45
  · have hkcs : kc = 15 ∨ kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_31_15
    · exact m50d_31_31
    · exact m50d_31_47
  · have hkcs : kc = 1 ∨ kc = 17 := by omega
    rcases hkcs with rfl | rfl
    · exact m50d_33_1
    · exact m50d_33_17
  · have hkcs : kc = 3 ∨ kc = 19 ∨ kc = 35 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_35_3
    · exact m50d_35_19
    · exact m50d_35_35
  · have hkcs : kc = 5 ∨ kc = 21 ∨ kc = 37 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_37_5
    · exact m50d_37_21
    · exact m50d_37_37
  · have hkcs : kc = 7 ∨ kc = 23 := by omega
    rcases hkcs with rfl | rfl
    · exact m50d_39_7
    · exact m50d_39_23
  · have hkcs : kc = 9 ∨ kc = 25 ∨ kc = 41 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_41_9
    · exact m50d_41_25
    · exact m50d_41_41
  · have hkcs : kc = 11 ∨ kc = 27 ∨ kc = 43 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_43_11
    · exact m50d_43_27
    · exact m50d_43_43
  · have hkcs : kc = 13 ∨ kc = 29 := by omega
    rcases hkcs with rfl | rfl
    · exact m50d_45_13
    · exact m50d_45_29
  · have hkcs : kc = 15 ∨ kc = 31 ∨ kc = 47 := by omega
    rcases hkcs with rfl | rfl | rfl
    · exact m50d_47_15
    · exact m50d_47_31
    · exact m50d_47_47

private theorem productRep_pos' {n : Nat} (h : ProductRep n) : 0 < n := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := h
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos hx) (Nat.pow_pos hy)) (Nat.pow_pos hz)) (Nat.pow_pos hw)

theorem mask_bounded_product_no_coprime_sum50 (a b c : Nat)
    (ha : ProductRep a) (hb : ProductRep b) (hc : ProductRep c)
    (hlt : c < 1125899906842624) (hg : a.gcd b = 1) : a + b ≠ c := by
  intro he
  exact residue48_no_coprime_sum m50E m50O m50Em m50hEm m50sAll m50dAll
    (m50complete a ha (by omega)) (m50complete b hb (by omega)) (m50complete c hc hlt)
    (productRep_pos' ha) (productRep_pos' hb) hg he
end JSP000780.Finite
