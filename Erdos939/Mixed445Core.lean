module
public import Erdos939.Mask50Core

@[expose] public section

namespace JSP000780.Finite

/-- Coverage predicate checking `covered48` only for `n ≥ LO`. -/
def covered48Hi (LO : Nat) (E O : Nat → SearchTree) (n : Nat) : Bool :=
  decide (n < LO) || covered48 E O n

theorem fast_cover48_hi_split {E O : Nat → SearchTree} {LO L B4 B5 B6 B7 T : Nat}
    (h4 : L ≤ (B4 + 1) ^ 4) (h5 : L ≤ (B5 + 1) ^ 5)
    (h6 : L ≤ (B6 + 1) ^ 6) (h7 : L ≤ (B7 + 1) ^ 7)
    (hsmall : ∀ x, x < T → x ≤ B4 → ∀ y, y ≤ B5 →
      (fastXY L B6 B7 x y).all (covered48Hi LO E O) = true)
    (hlarge : ∀ x, T ≤ x → x ≤ B4 →
      (fastAt L B5 B6 B7 x).all (covered48Hi LO E O) = true) :
    ∀ n, ProductRep n → LO ≤ n → n < L → covered48 E O n = true := by
  intro n h hge hlt
  have hc : covered48Hi LO E O n = true := by
    obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := h
    by_cases ht : x < T
    · obtain ⟨hb4, hb5, hm⟩ := fastXY_complete hx hy hz hw h4 h5 h6 h7 hlt
      exact List.all_eq_true.mp (hsmall x ht hb4 y hb5) _ hm
    · obtain ⟨hb4, hm⟩ := fastAt_complete hx hy hz hw h4 h5 h6 h7 hlt
      exact List.all_eq_true.mp (hlarge x (by omega) hb4) _ hm
  unfold covered48Hi at hc
  rcases (Bool.or_eq_true _ _).mp hc with h1 | h2
  · have := of_decide_eq_true h1; omega
  · exact h2

/-- Reversed primary mask certificate (`diffShift M n` bit set in `emRev`). -/
def evenMaskRevOK (M emRev : Nat) (xs : List Nat) : Bool :=
  xs.all fun n => bitAtFast emRev (diffShift M n)

theorem evenMaskRevOK_of_chunks {M emRev : Nat} {xs : List Nat}
    (step : Nat) (hstep : 0 < step) (k : Nat) (hk : xs.length ≤ k * step)
    (h : ∀ i, i < k → evenMaskRevOK M emRev ((xs.drop (i * step)).take step) = true) :
    evenMaskRevOK M emRev xs = true := by
  unfold evenMaskRevOK at *
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi : j / step < k :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hj (by rw [Nat.mul_comm]; exact hk))
  have hmod : j % step < step := Nat.mod_lt j hstep
  have hdiv : (j / step) * step + j % step = j := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod j step
  have hlen : j % step < ((xs.drop ((j / step) * step)).take step).length := by
    rw [List.length_take, List.length_drop]; omega
  have hmem : ((xs.drop ((j / step) * step)).take step)[j % step]'hlen ∈
      (xs.drop ((j / step) * step)).take step := List.getElem_mem hlen
  have hget := List.all_eq_true.mp (h (j / step) hi) _ hmem
  rw [List.getElem_take, List.getElem_drop] at hget
  simpa only [hdiv] using hget

/-- Combined reversed primary mask + secondary prefilter certificate. -/
def evenMaskRev2OK (M M2 emRev em2 : Nat) (xs : List Nat) : Bool :=
  xs.all fun n => bitAtFast emRev (diffShift M n) && bitAtFast em2 (n % M2)

theorem evenMaskRev2OK_of_chunks {M M2 emRev em2 : Nat} {xs : List Nat}
    (step : Nat) (hstep : 0 < step) (k : Nat) (hk : xs.length ≤ k * step)
    (h : ∀ i, i < k → evenMaskRev2OK M M2 emRev em2 ((xs.drop (i * step)).take step) = true) :
    evenMaskRev2OK M M2 emRev em2 xs = true := by
  unfold evenMaskRev2OK at *
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi : j / step < k :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hj (by rw [Nat.mul_comm]; exact hk))
  have hmod : j % step < step := Nat.mod_lt j hstep
  have hdiv : (j / step) * step + j % step = j := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod j step
  have hlen : j % step < ((xs.drop ((j / step) * step)).take step).length := by
    rw [List.length_take, List.length_drop]; omega
  have hmem : ((xs.drop ((j / step) * step)).take step)[j % step]'hlen ∈
      (xs.drop ((j / step) * step)).take step := List.getElem_mem hlen
  have hget := List.all_eq_true.mp (h (j / step) hi) _ hmem
  rw [List.getElem_take, List.getElem_drop] at hget
  simpa only [hdiv] using hget

theorem even_mem_to_maskedRev_of_em {M M2 em emRev em2 n : Nat} {t : SearchTree}
    (hok : evenMaskOK M M2 em em2 t.values = true)
    (hrev : evenMaskRevOK M emRev t.values = true)
    (hhas : t.has n = true) :
    maskedEvenRev M emRev (evenFast M2 em2 t) n = true := by
  have hmem : n ∈ t.values := SearchTree.has_sound t n hhas
  have hb2 := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hok n hmem)).2
  have hbr := List.all_eq_true.mp hrev n hmem
  simp only [maskedEvenRev, evenFast, hbr, hb2, hhas, Bool.and_self]

theorem even_mem_to_maskedRev2 {M M2 emRev em2 n : Nat} {t : SearchTree}
    (hok : evenMaskRev2OK M M2 emRev em2 t.values = true)
    (hhas : t.has n = true) :
    maskedEvenRev M emRev (evenFast M2 em2 t) n = true := by
  have hmem : n ∈ t.values := SearchTree.has_sound t n hhas
  have hbits := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hok n hmem)
  simp only [maskedEvenRev, evenFast, hbits.1, hbits.2, hhas, Bool.and_self]

/-- Certify that every element `c ∈ xs` with `c ≥ LO` appears in `C48 (c % 48)`. -/
def hiBucketsOK (LO : Nat) (C48 : Nat → List Nat) (xs : List Nat) : Bool :=
  xs.all fun c => if c < LO then true else (C48 (c % 48)).any fun x => decide (x = c)

theorem hiBucketsOK_sound {LO : Nat} {C48 : Nat → List Nat} {xs : List Nat}
    (h : hiBucketsOK LO C48 xs = true) {c : Nat} (hc : c ∈ xs) (hge : LO ≤ c) :
    c ∈ C48 (c % 48) := by
  have h' := List.all_eq_true.mp h c hc
  have hnlt : ¬ c < LO := by omega
  simp only [hnlt, ↓reduceIte] at h'
  obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h'
  exact of_decide_eq_true he ▸ hx

/-- Batch checker for `revDiffCert`. -/
def allRevDiffCerts (M emRev bm : Nat) (E : Nat → Bool) (K : KeyTree)
    (rows : List (Nat × List Nat)) : Bool :=
  rows.all fun p => revDiffCert M emRev bm E K p.1 p.2

/-- Row-wise exclusion proposition: no coprime pair `(a, c)` with `a ∈ as`, `c ∈ cs`,
`a < c`, and `E (c - a) = true`. -/
def revDiffPairsOK (E : Nat → Bool) (as cs : List Nat) : Prop :=
  ∀ a c, a ∈ as → c ∈ cs → a < c → E (c - a) = true → a.gcd c ≠ 1

theorem revDiffPairsOK_of_certs {M emRev bm : Nat} {E : Nat → Bool} {K : KeyTree}
    {as cs : List Nat} (hM : 0 < M) (hb : bucketOK M bm K as = true)
    (rows : List (Nat × List Nat))
    (heq : rows.map Prod.fst = cs)
    (hrows : allRevDiffCerts M emRev bm E K rows = true) :
    revDiffPairsOK (maskedEvenRev M emRev E) as cs := by
  intro a c ha hc hac he
  rw [← heq] at hc
  obtain ⟨⟨c', js⟩, hmem, hfst⟩ := List.mem_map.mp hc
  dsimp at hfst; subst hfst
  obtain ⟨hbit, hK⟩ := bucketOK_sound hb ha
  have hcok := List.all_eq_true.mp hrows (c', js) hmem
  exact revDiffCert_sound hM hbit hK hac hcok he

theorem mixed445_odd_even {LO HI : Nat} (hHI : HI = 2 * LO)
    (ELo OLo EHi OHi : Nat → SearchTree)
    (EmLo EmHi : Nat → Nat → Bool)
    (C48 : Nat → List Nat)
    (hEmLo : ∀ r3 n, r3 < 3 → (ELo r3).has n = true → EmLo r3 n = true)
    (hEmHi : ∀ r3 n, r3 < 3 → (EHi r3).has n = true → EmHi r3 n = true)
    (hCovLo : ∀ n, ProductRep n → n < LO → covered48 ELo OLo n = true)
    (hCovHi : ∀ n, ProductRep n → LO ≤ n → n < HI → covered48 EHi OHi n = true)
    (hA : ∀ kx kc, kx < 48 → kc < 48 → kx % 2 = 1 → kc % 2 = 1 →
      kx % 16 = kc % 16 → ¬ (kx % 3 = 0 ∧ kc % 3 = 0) →
      revDiffPairsOK (EmLo ((kc + 48 - kx) % 3)) (OLo kx).values (C48 kc))
    (hB : ∀ kx kc, kx < 48 → kc < 48 → kx % 2 = 1 → kc % 2 = 1 →
      kx % 16 = kc % 16 → ¬ (kx % 3 = 0 ∧ kc % 3 = 0) →
      revDiffPairsOK (EmHi ((kc + 48 - kx) % 3)) (OLo kx).values (C48 kc))
    (hC : ∀ kx kc, kx < 48 → kc < 48 → kx % 2 = 1 → kc % 2 = 1 →
      kx % 16 = kc % 16 → ¬ (kx % 3 = 0 ∧ kc % 3 = 0) →
      revDiffPairsOK (EmLo ((kc + 48 - kx) % 3)) (OHi kx).values (C48 kc))
    {x y c : Nat} (hx : ProductRep x) (hy : ProductRep y)
    (hxp : 0 < x) (hyp : 0 < y)
    (hx_odd : x % 2 = 1) (hy_even : y % 2 = 0)
    (hc_mem : c ∈ C48 (c % 48)) (hc_odd : c % 2 = 1) (hc_lt : c < HI)
    (hg : x.gcd y = 1) (he : x + y = c) : False := by
  have hgc : x.gcd c = 1 := by
    rw [← he, Nat.add_comm, Nat.gcd_add_self_right]; exact hg
  have hn3 : ¬ (x % 48 % 3 = 0 ∧ c % 48 % 3 = 0) :=
    fun h3 => three_dvd_not_coprime h3.1 h3.2 hgc
  have hsub : c - x = y := by omega
  have hr3 : (c % 48 + 48 - x % 48) % 3 = y % 3 := by omega
  have hxc : x < c := by omega
  by_cases hxlo : x < LO
  · have hcx := hCovLo x hx hxlo
    rcases covered48_cases hcx with ⟨hxe, _⟩ | ⟨_, hxmem⟩
    · omega
    · by_cases hylo : y < LO
      · have hcy := hCovLo y hy hylo
        rcases covered48_cases hcy with ⟨hye, hyhas⟩ | ⟨hyo, _⟩
        · have hd := hA (x % 48) (c % 48) (by omega) (by omega) (by omega) (by omega) (by omega) hn3
          rw [hr3] at hd
          exact hd x c hxmem hc_mem hxc (hEmLo (y % 3) (c - x) (by omega) (by simpa [hsub] using hyhas)) hgc
        · omega
      · have hcy := hCovHi y hy (by omega) (by omega)
        rcases covered48_cases hcy with ⟨hye, hyhas⟩ | ⟨hyo, _⟩
        · have hd := hB (x % 48) (c % 48) (by omega) (by omega) (by omega) (by omega) (by omega) hn3
          rw [hr3] at hd
          exact hd x c hxmem hc_mem hxc (hEmHi (y % 3) (c - x) (by omega) (by simpa [hsub] using hyhas)) hgc
        · omega
  · have hylo : y < LO := by omega
    have hcx := hCovHi x hx (by omega) (by omega)
    rcases covered48_cases hcx with ⟨hxe, _⟩ | ⟨_, hxmem⟩
    · omega
    · have hcy := hCovLo y hy hylo
      rcases covered48_cases hcy with ⟨hye, hyhas⟩ | ⟨hyo, _⟩
      · have hd := hC (x % 48) (c % 48) (by omega) (by omega) (by omega) (by omega) (by omega) hn3
        rw [hr3] at hd
        exact hd x c hxmem hc_mem hxc (hEmLo (y % 3) (c - x) (by omega) (by simpa [hsub] using hyhas)) hgc
      · omega

theorem mixed445_no_coprime_sum {LO HI : Nat} (hHI : HI = 2 * LO)
    (ELo OLo EHi OHi : Nat → SearchTree)
    (EmLo EmHi : Nat → Nat → Bool)
    (C48 : Nat → List Nat)
    (hEmLo : ∀ r3 n, r3 < 3 → (ELo r3).has n = true → EmLo r3 n = true)
    (hEmHi : ∀ r3 n, r3 < 3 → (EHi r3).has n = true → EmHi r3 n = true)
    (hCovLo : ∀ n, ProductRep n → n < LO → covered48 ELo OLo n = true)
    (hCovHi : ∀ n, ProductRep n → LO ≤ n → n < HI → covered48 EHi OHi n = true)
    (hA : ∀ kx kc, kx < 48 → kc < 48 → kx % 2 = 1 → kc % 2 = 1 →
      kx % 16 = kc % 16 → ¬ (kx % 3 = 0 ∧ kc % 3 = 0) →
      revDiffPairsOK (EmLo ((kc + 48 - kx) % 3)) (OLo kx).values (C48 kc))
    (hB : ∀ kx kc, kx < 48 → kc < 48 → kx % 2 = 1 → kc % 2 = 1 →
      kx % 16 = kc % 16 → ¬ (kx % 3 = 0 ∧ kc % 3 = 0) →
      revDiffPairsOK (EmHi ((kc + 48 - kx) % 3)) (OLo kx).values (C48 kc))
    (hC : ∀ kx kc, kx < 48 → kc < 48 → kx % 2 = 1 → kc % 2 = 1 →
      kx % 16 = kc % 16 → ¬ (kx % 3 = 0 ∧ kc % 3 = 0) →
      revDiffPairsOK (EmLo ((kc + 48 - kx) % 3)) (OHi kx).values (C48 kc))
    {a b c : Nat} (ha : ProductRep a) (hb : ProductRep b)
    (hap : 0 < a) (hbp : 0 < b)
    (hc_mem : c ∈ C48 (c % 48)) (hc_odd : c % 2 = 1) (hc_lt : c < HI)
    (hg : a.gcd b = 1) : a + b ≠ c := by
  intro he
  by_cases hao : a % 2 = 1
  · exact mixed445_odd_even hHI ELo OLo EHi OHi EmLo EmHi C48 hEmLo hEmHi hCovLo hCovHi hA hB hC
      ha hb hap hbp hao (by omega) hc_mem hc_odd hc_lt hg he
  · exact mixed445_odd_even hHI ELo OLo EHi OHi EmLo EmHi C48 hEmLo hEmHi hCovLo hCovHi hA hB hC
      hb ha hbp hap (by omega) (by omega) hc_mem hc_odd hc_lt (by rwa [Nat.gcd_comm]) (by omega)

end JSP000780.Finite
