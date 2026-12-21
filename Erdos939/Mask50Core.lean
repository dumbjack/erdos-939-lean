module
public import Erdos939.Coverage

@[expose] public section

namespace JSP000780.Finite

/-- Kernel-fast bit test using `Nat.shiftRight` (avoids allocating `2 ^ i` as a big integer). -/
def bitAtFast (m i : Nat) : Bool := decide ((m >>> i) % 2 = 1)

theorem bitAtFast_eq (m i : Nat) : bitAtFast m i = bitAt m i := by
  unfold bitAtFast bitAt
  rw [Nat.shiftRight_eq_div_pow]

theorem bitAtFast_testBit (m i : Nat) : bitAtFast m i = m.testBit i := by
  rw [bitAtFast_eq, bitAt_eq]

/-- Fast odd-bucket certificate equivalent to `r6`'s `bucketOK`. -/
def bucketOKFast (M mask : Nat) (K : KeyTree) (xs : List Nat) : Bool :=
  xs.all fun n => bitAtFast mask (n % M) && decide (K.get (n % M) = n)

theorem bucketOKFast_sound {M mask : Nat} {K : KeyTree} {xs : List Nat}
    (h : bucketOKFast M mask K xs = true) : bucketOK M mask K xs = true := by
  unfold bucketOKFast at h
  unfold bucketOK
  apply List.all_eq_true.mpr
  intro n hn
  have h' := List.all_eq_true.mp h n hn
  rwa [bitAtFast_eq] at h'

/-- Fast even-mask certificate (primary modulus `M` and secondary prefilter `M2`). -/
def evenMaskOK (M M2 em em2 : Nat) (xs : List Nat) : Bool :=
  xs.all fun n => bitAtFast em (n % M) && bitAtFast em2 (n % M2)

/-- Secondary prefiltered even membership oracle. -/
def evenFast (M2 em2 : Nat) (t : SearchTree) (n : Nat) : Bool :=
  bitAtFast em2 (n % M2) && t.has n

theorem evenMaskOK_of_chunks {M M2 em em2 : Nat} {xs : List Nat}
    (step : Nat) (hstep : 0 < step) (k : Nat) (hk : xs.length ≤ k * step)
    (h : ∀ i, i < k → evenMaskOK M M2 em em2 ((xs.drop (i * step)).take step) = true) :
    evenMaskOK M M2 em em2 xs = true := by
  unfold evenMaskOK at *
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi : j / step < k := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hj (by rw [Nat.mul_comm]; exact hk))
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

theorem even_mem_to_masked {M M2 em em2 n : Nat} {t : SearchTree}
    (hok : evenMaskOK M M2 em em2 t.values = true) (hhas : t.has n = true) :
    maskedEven M em (evenFast M2 em2 t) n = true := by
  have hmem : n ∈ t.values := SearchTree.has_sound t n hhas
  have hbits := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hok n hmem)
  have hb1 : bitAt em (n % M) = true := (bitAtFast_eq em (n % M)) ▸ hbits.1
  simp only [maskedEven, evenFast, hb1, hbits.2, hhas, Bool.and_self]

/-- Helper for combining `allSumCerts` chunk lists into `sumRows`. -/
theorem sumRows_of_cert_chunks {M em bm : Nat} {E : Nat → Bool} {K : KeyTree}
    {bs : List Nat} (hM : 0 < M) (hb : bucketOK M bm K bs = true)
    (chunks : List (List (Nat × List Nat)))
    (hc : ∀ c ∈ chunks, allSumCerts M em bm E K c = true) :
    sumRows (maskedEven M em E) (chunks.flatMap (List.map Prod.fst)) bs = true := by
  induction chunks with
  | nil => simp [sumRows]
  | cons c cs ih =>
    have hc1 := allSumCerts_sound hM hb (hc c (List.mem_cons_self ..))
    have hc2 := ih (fun x hx => hc x (List.mem_cons_of_mem c hx))
    simp only [List.flatMap_cons, sumRows, List.all_append] at *
    rw [hc1, hc2]; rfl

/-- Helper for combining `allDiffCerts` chunk lists into `diffRows`. -/
theorem diffRows_of_cert_chunks {M em bm : Nat} {E : Nat → Bool} {K : KeyTree}
    {cs : List Nat} (hM : 0 < M) (hc_ok : bucketOK M bm K cs = true)
    (chunks : List (List (Nat × List Nat)))
    (hc : ∀ c ∈ chunks, allDiffCerts M em bm E K c = true) :
    diffRows (maskedEven M em E) (chunks.flatMap (List.map Prod.fst)) cs = true := by
  induction chunks with
  | nil => simp [diffRows]
  | cons c rest ih =>
    have hc1 := allDiffCerts_sound hM hc_ok (hc c (List.mem_cons_self ..))
    have hc2 := ih (fun x hx => hc x (List.mem_cons_of_mem c hx))
    simp only [List.flatMap_cons, diffRows, List.all_append] at *
    rw [hc1, hc2]; rfl

theorem sumRows_of_sublist_eq {E : Nat → Bool} {as as' bs : List Nat}
    (heq : as' = as) (h : sumRows E as' bs = true) : sumRows E as bs = true :=
  heq ▸ h

theorem diffRows_of_sublist_eq {E : Nat → Bool} {as as' cs : List Nat}
    (heq : as' = as) (h : diffRows E as' cs = true) : diffRows E as cs = true :=
  heq ▸ h

/-- Pure-tree coverage predicate split mod 16 & mod 3 (even) and mod 48 (odd). -/
def covered48 (E : Nat → SearchTree) (O : Nat → SearchTree) (n : Nat) : Bool :=
  if n % 16 = 0 then (E (n % 3)).has n else decide (n % 2 = 1) && (O (n % 48)).has n

theorem covered48_cases {E O : Nat → SearchTree} {n : Nat}
    (h : covered48 E O n = true) :
    (n % 16 = 0 ∧ (E (n % 3)).has n = true) ∨
    (n % 2 = 1 ∧ n ∈ (O (n % 48)).values) := by
  unfold covered48 at h
  split at h
  next he => exact Or.inl ⟨he, h⟩
  next he =>
    have hh := (Bool.and_eq_true _ _).mp h
    exact Or.inr ⟨of_decide_eq_true hh.1, SearchTree.has_sound _ _ hh.2⟩

theorem fast_cover48_split {E O : Nat → SearchTree} {L B4 B5 B6 B7 T : Nat}
    (h4 : L ≤ (B4 + 1) ^ 4) (h5 : L ≤ (B5 + 1) ^ 5)
    (h6 : L ≤ (B6 + 1) ^ 6) (h7 : L ≤ (B7 + 1) ^ 7)
    (hsmall : ∀ x, x < T → x ≤ B4 → ∀ y, y ≤ B5 → (fastXY L B6 B7 x y).all (covered48 E O) = true)
    (hlarge : ∀ x, T ≤ x → x ≤ B4 → (fastAt L B5 B6 B7 x).all (covered48 E O) = true) :
    ∀ n, ProductRep n → n < L → covered48 E O n = true := by
  intro n h hlt
  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := h
  by_cases ht : x < T
  · obtain ⟨hb4, hb5, hm⟩ := fastXY_complete hx hy hz hw h4 h5 h6 h7 hlt
    exact List.all_eq_true.mp (hsmall x ht hb4 y hb5) _ hm
  · obtain ⟨hb4, hm⟩ := fastAt_complete hx hy hz hw h4 h5 h6 h7 hlt
    exact List.all_eq_true.mp (hlarge x (by omega) hb4) _ hm

theorem three_dvd_not_coprime {a b : Nat} (ha : a % 48 % 3 = 0) (hb : b % 48 % 3 = 0) :
    a.gcd b ≠ 1 := by
  intro hg
  have ha' : 3 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hb' : 3 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have h := Nat.dvd_gcd ha' hb'
  rw [hg] at h
  exact (by decide : ¬ 3 ∣ 1) h

/-- Residue mod 48 exclusion (skips `3 ∣ a ∧ 3 ∣ b` and uses `a + b = b + a` symmetry for sums). -/
theorem residue48_no_coprime_sum (E O : Nat → SearchTree) (Em : Nat → Nat → Bool)
    (hEm : ∀ r3 n, r3 < 3 → (E r3).has n = true → Em r3 n = true)
    (hs : ∀ ka kb, ka < 48 → kb < 48 → ka % 2 = 1 → kb % 2 = 1 →
      (ka + kb) % 16 = 0 → ¬ (ka % 3 = 0 ∧ kb % 3 = 0) → ka < kb →
      sumRows (Em ((ka + kb) % 3)) (O ka).values (O kb).values = true ∨
      sumRows (Em ((ka + kb) % 3)) (O kb).values (O ka).values = true)
    (hd : ∀ ka kc, ka < 48 → kc < 48 → ka % 2 = 1 → kc % 2 = 1 →
      ka % 16 = kc % 16 → ¬ (ka % 3 = 0 ∧ kc % 3 = 0) →
      diffRows (Em ((kc + 48 - ka) % 3)) (O ka).values (O kc).values = true)
    {a b c : Nat}
    (ha : covered48 E O a = true) (hb : covered48 E O b = true) (hc : covered48 E O c = true)
    (hap : 0 < a) (hbp : 0 < b) (hg : a.gcd b = 1) : a + b ≠ c := by
  intro he
  rcases covered48_cases ha with ⟨hae, hal⟩ | ⟨hao, hal⟩
  · rcases covered48_cases hb with ⟨hbe, hbl⟩ | ⟨hbo, hbl⟩
    · exact even_not_coprime hae hbe hg
    · rcases covered48_cases hc with ⟨hce, _⟩ | ⟨hco, hcl⟩
      · omega
      · have hgc : b.gcd c = 1 := by
          rw [← he, Nat.gcd_add_self_right, Nat.gcd_comm]; exact hg
        have hn3 : ¬ (b % 48 % 3 = 0 ∧ c % 48 % 3 = 0) :=
          fun h3 => three_dvd_not_coprime h3.1 h3.2 hgc
        have hdd := hd (b % 48) (c % 48) (by omega) (by omega) (by omega) (by omega) (by omega) hn3
        have hr3 : (c % 48 + 48 - b % 48) % 3 = a % 3 := by omega
        rw [hr3] at hdd
        have hsub : c - b = a := by omega
        exact diffRows_sound hdd hbl hcl (by omega)
          (hEm (a % 3) (c - b) (by omega) (by simpa [hsub] using hal)) hgc
  · rcases covered48_cases hb with ⟨hbe, hbl⟩ | ⟨hbo, hbl⟩
    · rcases covered48_cases hc with ⟨hce, _⟩ | ⟨hco, hcl⟩
      · omega
      · have hgc : a.gcd c = 1 := by
          rw [← he, Nat.add_comm, Nat.gcd_add_self_right]; exact hg
        have hn3 : ¬ (a % 48 % 3 = 0 ∧ c % 48 % 3 = 0) :=
          fun h3 => three_dvd_not_coprime h3.1 h3.2 hgc
        have hdd := hd (a % 48) (c % 48) (by omega) (by omega) (by omega) (by omega) (by omega) hn3
        have hr3 : (c % 48 + 48 - a % 48) % 3 = b % 3 := by omega
        rw [hr3] at hdd
        have hsub : c - a = b := by omega
        exact diffRows_sound hdd hal hcl (by omega)
          (hEm (b % 3) (c - a) (by omega) (by simpa [hsub] using hbl)) hgc
    · rcases covered48_cases hc with ⟨hce, hcl⟩ | ⟨hco, _⟩
      · have hn3 : ¬ (a % 48 % 3 = 0 ∧ b % 48 % 3 = 0) :=
          fun h3 => three_dvd_not_coprime h3.1 h3.2 hg
        have hne : a % 48 ≠ b % 48 := by omega
        by_cases hlt : a % 48 < b % 48
        · have hss := hs (a % 48) (b % 48) (by omega) (by omega) (by omega) (by omega)
            (by omega) hn3 hlt
          have hr3 : (a % 48 + b % 48) % 3 = c % 3 := by omega
          rw [hr3] at hss
          have hem : Em (c % 3) (a + b) = true :=
            hEm (c % 3) (a + b) (by omega) (by simpa [he] using hcl)
          rcases hss with h1 | h2
          · exact sumRows_sound h1 hal hbl hem hg
          · exact sumRows_sound h2 hbl hal (by simpa [Nat.add_comm] using hem)
              (by rwa [Nat.gcd_comm])
        · have hss := hs (b % 48) (a % 48) (by omega) (by omega) (by omega) (by omega)
            (by omega) (fun h => hn3 ⟨h.2, h.1⟩) (by omega)
          have hr3 : (b % 48 + a % 48) % 3 = c % 3 := by omega
          rw [hr3] at hss
          have hem : Em (c % 3) (b + a) = true :=
            hEm (c % 3) (b + a) (by omega) (by simpa [Nat.add_comm, he] using hcl)
          rcases hss with h1 | h2
          · exact sumRows_sound h1 hbl hal hem (by rwa [Nat.gcd_comm])
          · exact sumRows_sound h2 hal hbl (by simpa [Nat.add_comm] using hem) hg
      · omega

/-! ### Reverse difference certificate (for `Mixed445`: iterate `c`, intersect against odd `a` and reversed even `e`) -/

def maskedEvenRev (M emRev : Nat) (E : Nat → Bool) (n : Nat) : Bool :=
  bitAtFast emRev (diffShift M n) && E n

def revDiffCert (M emRev bm : Nat) (E : Nat → Bool) (K : KeyTree) (c : Nat) (js : List Nat) : Bool :=
  shortlistOK M emRev bm (diffShift M c) js &&
  js.all fun j => if K.get j < c then
    if E (c - K.get j) then decide ((K.get j).gcd c ≠ 1) else true else true

theorem rev_diff_mod_shift (M a c : Nat) (hM : 0 < M) (hac : a ≤ c) :
    diffShift M (c - a) = (a % M + diffShift M c) % M := by
  unfold diffShift
  rw [Nat.add_mod_mod]
  have ha := Nat.mod_lt a hM
  have hc := Nat.mod_lt c hM
  have hd := Nat.mod_lt (c - a) hM
  have h1 : ((c - a) + a) % M = c % M := by rw [Nat.sub_add_cancel hac]
  rw [Nat.add_mod] at h1
  by_cases hle : (c - a) % M + a % M < M
  · rw [Nat.mod_eq_of_lt hle] at h1
    by_cases hca0 : (c - a) % M = 0
    · have h2 : a % M = c % M := by omega
      rw [hca0, h2, Nat.sub_zero, Nat.mod_self]
      rw [show (c % M + (M - c % M)) = M by omega, Nat.mod_self]
    · have h2 : M - (c - a) % M < M := by omega
      have h3 : a % M + (M - c % M) = M - (c - a) % M := by omega
      rw [h3, Nat.mod_eq_of_lt h2]
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ (c - a) % M + a % M),
      Nat.mod_eq_of_lt (by omega)] at h1
    have hca0 : (c - a) % M ≠ 0 := by omega
    have h2 : M - (c - a) % M < M := by omega
    have h3 : a % M + (M - c % M) = (M - (c - a) % M) + M := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt h2]

theorem revDiffCert_sound {M emRev bm a c : Nat} {E : Nat → Bool} {K : KeyTree} {js : List Nat}
    (hM : 0 < M) (ha : bm.testBit (a % M) = true) (hK : K.get (a % M) = a)
    (hac : a < c) (h : revDiffCert M emRev bm E K c js = true)
    (he : maskedEvenRev M emRev E (c - a) = true) : a.gcd c ≠ 1 := by
  have hh := (Bool.and_eq_true _ _).mp h
  have hme := (Bool.and_eq_true _ _).mp he
  have hbit : emRev.testBit (diffShift M (c - a)) = true :=
    (bitAtFast_testBit _ _).symm ▸ hme.1
  rw [rev_diff_mod_shift M a c hM (by omega)] at hbit
  have hm := shortlist_sound (Nat.mod_lt _ hM) (Nat.mod_lt a hM) ha hbit hh.1
  have hcheck := List.all_eq_true.mp hh.2 _ hm
  simpa [hK, hac, hme.2] using hcheck

end JSP000780.Finite
