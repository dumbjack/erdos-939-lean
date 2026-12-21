module
public import Erdos939.Mask50Core

@[expose] public section

/-!
# `EvenV2Core` — Pure-Kernel Odd-Only Coverage & Collision-Tolerant Even-`c` Sieve

Proves that no coprime `4`-full sum `a + b = c` (`ProductRep a, ProductRep b, ProductRep c`)
has `c ∈ [LO, HI)` with exact dyadic valuation `v_2(c) = v2` (so `c = 2 ^ v2 * m`, `m` odd,
and `a + b ≡ 2 ^ v2 (mod 2 ^ (v2 + 1))`).

Key optimizations over `Mask50Core`:
1. **Zero-allocation odd-only coverage (`allOddPow`)**: since `a, b, m` are all odd `4`-full,
   we only traverse odd `(x, y, z, w)` tuples (skipping ~84% of tuples), simultaneously
   certifying `O (n % MOD)` membership for `n < HI` and `C ((shift * n) % 3)` membership
   for `n ∈ [mLo, mHi)`.
2. **Collision-tolerant bucket verification (`bucketMainOK`)**: pulls the handful of mod-`M`
   collisions in each bucket into a tiny `extras : List Nat` checked directly via `sumRows`,
   so any prime `M` works with zero collision-hunting overhead.
3. **Bucket-pair symmetry (`ka < kb`)**: because `a + b ≡ 2 ^ v2 (mod 2 ^ (v2 + 1))` forces
   `a % MOD ≠ b % MOD`, we only scan pairs with `ka < kb` and pick the smaller bucket as outer loop.
-/

namespace JSP000780.Finite

/-- Zero-allocation upward odd-power checker: checks `cont (base * v ^ exp)` for odd
`v, v + 2, ..., v + 2 * (fuel - 1)` while `base * v ^ exp < L`. -/
def allOddPow (L base exp : Nat) (cont : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, v =>
    let p := base * v ^ exp
    if p < L then cont p && allOddPow L base exp cont fuel (v + 2) else true

private theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (nat_pow_le_pow_left h n) h

private theorem nat_lt_of_pow_lt_pow {a b n : Nat} (h : a ^ n < b ^ n) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := Nat.le_of_not_lt hab
    exact absurd (Nat.lt_of_lt_of_le h (nat_pow_le_pow_left hle n)) (Nat.lt_irrefl _)

private theorem odd_of_mul_odd {a b : Nat} (h : (a * b) % 2 = 1) : a % 2 = 1 ∧ b % 2 = 1 := by
  rw [Nat.mul_mod] at h
  match h1 : a % 2, h2 : b % 2 with
  | 1, 1 => exact ⟨rfl, rfl⟩
  | 0, _ => rw [h1, Nat.zero_mul] at h; cases h
  | _, 0 => rw [h2, Nat.mul_zero] at h; cases h
  | _ + 2, _ => have := Nat.mod_lt a (by decide : 0 < 2); omega
  | _, _ + 2 => have := Nat.mod_lt b (by decide : 0 < 2); omega

private theorem odd_of_pow_odd {a : Nat} : ∀ {n : Nat}, 0 < n → (a ^ n) % 2 = 1 → a % 2 = 1
  | 0, hn, _ => by omega
  | _ + 1, _, h => by
    rw [Nat.pow_succ] at h
    exact (odd_of_mul_odd h).2

theorem allOddPow_sound {L base exp : Nat} {cont : Nat → Bool} :
    ∀ {fuel v w : Nat},
      allOddPow L base exp cont fuel v = true →
      v ≤ w → w % 2 = v % 2 → w < v + 2 * fuel →
      base * w ^ exp < L → cont (base * w ^ exp) = true
  | 0, _, _, _, hvw, _, hwf, _ => by omega
  | fuel + 1, v, w, hall, hvw, hpar, hwf, hlt => by
    unfold allOddPow at hall
    dsimp only at hall
    have hvle : base * v ^ exp ≤ base * w ^ exp :=
      Nat.mul_le_mul_left base (nat_pow_le_pow_left hvw exp)
    have hvlt : base * v ^ exp < L := Nat.lt_of_le_of_lt hvle hlt
    simp only [hvlt, ↓reduceIte] at hall
    have hb := (Bool.and_eq_true _ _).mp hall
    by_cases heq : w = v
    · exact heq ▸ hb.1
    · exact allOddPow_sound hb.2 (by omega) (by omega) (by omega) hlt

/-- Odd-only coverage predicate for `n < HI`, also placing `shift * n` into `C` when `n ∈ [mLo, mHi)`. -/
def oddCovered (MOD shift mLo mHi : Nat) (O C : Nat → SearchTree) (n : Nat) : Bool :=
  (O (n % MOD)).has n &&
    (if mLo ≤ n && n < mHi then (C ((shift * n) % 3)).has (shift * n) else true)

/-- Check all odd `(z, w)` with `p2 * z ^ 6 * w ^ 7 < L`. -/
def allOddZW (L B6f B7f : Nat) (chk : Nat → Bool) (p2 : Nat) : Bool :=
  allOddPow L p2 6 (fun p3 => allOddPow L p3 7 chk B7f 1) B6f 1

/-- Check all odd `(y, z, w)` with `p1 * y ^ 5 * z ^ 6 * w ^ 7 < L`. -/
def allOddYZW (L B5f B6f B7f : Nat) (chk : Nat → Bool) (p1 : Nat) : Bool :=
  allOddPow L p1 5 (allOddZW L B6f B7f chk) B5f 1

theorem allOdd_cover_range {L B4f B5f B6f B7f : Nat} {chk : Nat → Bool}
    (h4 : L ≤ (1 + 2 * B4f) ^ 4) (h5 : L ≤ (1 + 2 * B5f) ^ 5)
    (h6 : L ≤ (1 + 2 * B6f) ^ 6) (h7 : L ≤ (1 + 2 * B7f) ^ 7)
    (hsmall : ∀ x, 1 ≤ x → x % 2 = 1 → x < 1 + 2 * B4f →
      allOddPow L (x ^ 4) 5 (allOddZW L B6f B7f chk) B5f 1 = true) :
    ∀ n, ProductRep n → n % 2 = 1 → n < L → chk n = true := by
  intro n ⟨x, y, z, w, hx, hy, hz, hw, heq⟩ hodd hlt
  subst heq
  have h1 := odd_of_mul_odd hodd
  have h2 := odd_of_mul_odd h1.1
  have h3 := odd_of_mul_odd h2.1
  have hxo := odd_of_pow_odd (by decide) h3.1
  have hyo := odd_of_pow_odd (by decide) h3.2
  have hzo := odd_of_pow_odd (by decide) h2.2
  have hwo := odd_of_pow_odd (by decide) h1.2
  have hp1_pos : 1 ≤ x ^ 4 := Nat.one_le_pow 4 x hx
  have hp2_pos : 1 ≤ y ^ 5 := Nat.one_le_pow 5 y hy
  have hp3_pos : 1 ≤ z ^ 6 := Nat.one_le_pow 6 z hz
  have hp4_pos : 1 ≤ w ^ 7 := Nat.one_le_pow 7 w hw
  have h12 : 1 ≤ x ^ 4 * y ^ 5 := Nat.mul_le_mul hp1_pos hp2_pos
  have h123 : 1 ≤ x ^ 4 * y ^ 5 * z ^ 6 := Nat.mul_le_mul h12 hp3_pos
  have h234 : 1 ≤ y ^ 5 * z ^ 6 * w ^ 7 := Nat.mul_le_mul (Nat.mul_le_mul hp2_pos hp3_pos) hp4_pos
  have h34 : 1 ≤ z ^ 6 * w ^ 7 := Nat.mul_le_mul hp3_pos hp4_pos
  have hx4 : x ^ 4 < L := by
    have : x ^ 4 * 1 ≤ x ^ 4 * (y ^ 5 * z ^ 6 * w ^ 7) := Nat.mul_le_mul_left _ h234
    rw [Nat.mul_one, ← Nat.mul_assoc, ← Nat.mul_assoc] at this
    exact Nat.lt_of_le_of_lt this hlt
  have hy5 : y ^ 5 < L := by
    have : 1 * y ^ 5 * 1 ≤ x ^ 4 * y ^ 5 * (z ^ 6 * w ^ 7) :=
      Nat.mul_le_mul (Nat.mul_le_mul hp1_pos (Nat.le_refl _)) h34
    rw [Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc] at this
    exact Nat.lt_of_le_of_lt this hlt
  have hz6 : z ^ 6 < L := by
    have : 1 * z ^ 6 * 1 ≤ (x ^ 4 * y ^ 5) * z ^ 6 * w ^ 7 :=
      Nat.mul_le_mul (Nat.mul_le_mul h12 (Nat.le_refl _)) hp4_pos
    rw [Nat.one_mul, Nat.mul_one] at this
    exact Nat.lt_of_le_of_lt this hlt
  have hw7 : w ^ 7 < L := by
    have : 1 * w ^ 7 ≤ (x ^ 4 * y ^ 5 * z ^ 6) * w ^ 7 := Nat.mul_le_mul h123 (Nat.le_refl _)
    rw [Nat.one_mul] at this
    exact Nat.lt_of_le_of_lt this hlt
  have hxlt : x < 1 + 2 * B4f := nat_lt_of_pow_lt_pow (Nat.lt_of_lt_of_le hx4 h4)
  have hylt : y < 1 + 2 * B5f := nat_lt_of_pow_lt_pow (Nat.lt_of_lt_of_le hy5 h5)
  have hzlt : z < 1 + 2 * B6f := nat_lt_of_pow_lt_pow (Nat.lt_of_lt_of_le hz6 h6)
  have hwlt : w < 1 + 2 * B7f := nat_lt_of_pow_lt_pow (Nat.lt_of_lt_of_le hw7 h7)
  have hp123_lt : x ^ 4 * y ^ 5 * z ^ 6 < L := by
    have : (x ^ 4 * y ^ 5 * z ^ 6) * 1 ≤ (x ^ 4 * y ^ 5 * z ^ 6) * w ^ 7 := Nat.mul_le_mul_left _ hp4_pos
    rw [Nat.mul_one] at this
    exact Nat.lt_of_le_of_lt this hlt
  have hp12_lt : x ^ 4 * y ^ 5 < L := by
    have : (x ^ 4 * y ^ 5) * 1 ≤ (x ^ 4 * y ^ 5) * z ^ 6 := Nat.mul_le_mul_left _ hp3_pos
    rw [Nat.mul_one] at this
    exact Nat.lt_of_le_of_lt this hp123_lt
  have hy_ok := allOddPow_sound (hsmall x hx hxo hxlt) hy (by omega) hylt hp12_lt
  have hz_ok := allOddPow_sound hy_ok hz (by omega) hzlt hp123_lt
  exact allOddPow_sound hz_ok hw (by omega) hwlt hlt

/-- Helper turning a chunked `allOddPow L 1 4 (allOddYZW ...)` check into pointwise `x`. -/
theorem odd_x_of_chunk {L B5f B6f B7f st fuel x : Nat} {chk : Nat → Bool}
    (h : allOddPow L 1 4 (allOddYZW L B5f B6f B7f chk) fuel st = true)
    (hst : st ≤ x) (hpar : x % 2 = st % 2) (hltf : x < st + 2 * fuel) :
    allOddPow L (x ^ 4) 5 (allOddZW L B6f B7f chk) B5f 1 = true := by
  by_cases hx4 : 1 * x ^ 4 < L
  · have hr := allOddPow_sound h hst hpar hltf hx4
    rw [Nat.one_mul] at hr
    exact hr
  · rw [Nat.one_mul] at hx4
    cases B5f with
    | zero => rfl
    | succ f =>
      unfold allOddPow
      dsimp only
      simp only [Nat.one_pow, Nat.mul_one, hx4, ↓reduceIte]

/-- Helper turning chunked `y` checks (for a fixed odd `x`) into `allOddPow L (x ^ 4) 5 ...`. -/
theorem allOddPow_split {L base exp fuel st : Nat} {cont : Nat → Bool}
    (h : ∀ w, st ≤ w → w % 2 = st % 2 → w < st + 2 * fuel → base * w ^ exp < L →
      cont (base * w ^ exp) = true) :
    allOddPow L base exp cont fuel st = true := by
  induction fuel generalizing st with
  | zero => rfl
  | succ f ih =>
    unfold allOddPow
    dsimp only
    by_cases hlt : base * st ^ exp < L
    · simp only [hlt, ↓reduceIte, Bool.and_eq_true]
      exact ⟨h st (Nat.le_refl _) rfl (by omega) hlt,
        ih (fun w h1 h2 h3 h4 => h w (by omega) (by omega) (by omega) h4)⟩
    · simp [hlt]

/-- Extract `O` membership and `C` membership from `oddCovered`. -/
theorem oddCovered_mem_O {MOD shift mLo mHi : Nat} {O C : Nat → SearchTree} {n : Nat}
    (h : oddCovered MOD shift mLo mHi O C n = true) : n ∈ (O (n % MOD)).values :=
  SearchTree.has_sound _ _ ((Bool.and_eq_true _ _).mp h).1

theorem oddCovered_mem_C {MOD shift mLo mHi : Nat} {O C : Nat → SearchTree} {m : Nat}
    (h : oddCovered MOD shift mLo mHi O C m = true) (hlo : mLo ≤ m) (hhi : m < mHi) :
    (C ((shift * m) % 3)).has (shift * m) = true := by
  have h2 := ((Bool.and_eq_true _ _).mp h).2
  have hc : (decide (mLo ≤ m) && decide (m < mHi)) = true := by simp [hlo, hhi]
  simpa [hlo, hhi] using h2

/-- Collision-tolerant bucket certificate: every `n ∈ xs` is either in `extras` or uniquely
stored in `K` at `n % M` with `mask` bit `n % M` set. -/
def bucketMainOK (M mask : Nat) (K : KeyTree) (extras xs : List Nat) : Bool :=
  xs.all fun n => extras.contains n || (bitAtFast mask (n % M) && decide (K.get (n % M) = n))

theorem bucketMainOK_sound {M mask : Nat} {K : KeyTree} {extras xs : List Nat}
    (h : bucketMainOK M mask K extras xs = true) {n : Nat} (hn : n ∈ xs) :
    n ∈ extras ∨ (mask.testBit (n % M) = true ∧ K.get (n % M) = n) := by
  have h' := List.all_eq_true.mp h n hn
  rcases (Bool.or_eq_true _ _).mp h' with he | hm
  · exact Or.inl (List.contains_iff_mem.mp he)
  · have hb := (Bool.and_eq_true _ _).mp hm
    exact Or.inr ⟨(bitAtFast_testBit _ _).symm ▸ hb.1, of_decide_eq_true hb.2⟩

/-- Pair exclusion proposition (without requiring `bucketOK` on colliding elements). -/
def sumPairsOK (E : Nat → Bool) (as bs : List Nat) : Prop :=
  ∀ a b, a ∈ as → b ∈ bs → E (a + b) = true → a.gcd b ≠ 1

theorem sumCert_single_sound {M em bm a b : Nat} {E : Nat → Bool} {K : KeyTree} {js : List Nat}
    (hM : 0 < M) (hb : bm.testBit (b % M) = true) (hK : K.get (b % M) = b)
    (hc : sumCert M em bm E K a js = true)
    (he : maskedEven M em E (a + b) = true) : a.gcd b ≠ 1 := by
  have hh := (Bool.and_eq_true _ _).mp hc
  have hme := (Bool.and_eq_true _ _).mp he
  have hbit : em.testBit ((b % M + a % M) % M) = true := by
    have h1 : em.testBit ((a + b) % M) = true := (bitAt_eq _ _).symm ▸ hme.1
    rw [Nat.add_comm a b, Nat.add_mod] at h1
    exact h1
  have hm := shortlist_sound (Nat.mod_lt a hM) (Nat.mod_lt b hM) hb hbit hh.1
  have hchk := List.all_eq_true.mp hh.2 _ hm
  simpa [hK, hme.2] using hchk

theorem sumPairsOK_of_chunks {M em bm : Nat} {E : Nat → Bool} {K : KeyTree}
    {as bs extras : List Nat} (hM : 0 < M)
    (hb : bucketMainOK M bm K extras bs = true)
    (hex : sumRows E extras as = true)
    (chunks : List (List (Nat × List Nat)))
    (heq : chunks.flatMap (List.map Prod.fst) = as)
    (hc : ∀ ch ∈ chunks, allSumCerts M em bm E K ch = true) :
    sumPairsOK (maskedEven M em E) as bs := by
  intro a b ha hb_mem he
  rcases bucketMainOK_sound hb hb_mem with hbe | ⟨hbit, hK⟩
  · have hE : E (a + b) = true := ((Bool.and_eq_true _ _).mp he).2
    have hneq := sumRows_sound hex hbe ha (by rwa [Nat.add_comm])
    rwa [Nat.gcd_comm] at hneq
  · rw [← heq] at ha
    obtain ⟨ch, hch, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨⟨a', js⟩, hp, hfst⟩ := List.mem_map.mp ha'
    dsimp at hfst; subst hfst
    have hsc := List.all_eq_true.mp (hc ch hch) (a', js) hp
    exact sumCert_single_sound hM hbit hK hsc he

theorem sumPairsOK_of_single {M em bm : Nat} {E : Nat → Bool} {K : KeyTree}
    {as bs extras : List Nat} (hM : 0 < M)
    (hb : bucketMainOK M bm K extras bs = true)
    (hex : sumRows E extras as = true)
    (rows : List (Nat × List Nat))
    (heq : rows.map Prod.fst = as)
    (hc : allSumCerts M em bm E K rows = true) :
    sumPairsOK (maskedEven M em E) as bs := by
  intro a b ha hb_mem he
  rcases bucketMainOK_sound hb hb_mem with hbe | ⟨hbit, hK⟩
  · have hE : E (a + b) = true := ((Bool.and_eq_true _ _).mp he).2
    have hneq := sumRows_sound hex hbe ha (by rwa [Nat.add_comm])
    rwa [Nat.gcd_comm] at hneq
  · rw [← heq] at ha
    obtain ⟨⟨a', js⟩, hp, hfst⟩ := List.mem_map.mp ha
    dsimp at hfst; subst hfst
    exact sumCert_single_sound hM hbit hK (List.all_eq_true.mp hc (a', js) hp) he

theorem sumPairsOK_comm {E : Nat → Bool} {as bs : List Nat}
    (h : sumPairsOK E as bs) : sumPairsOK E bs as :=
  fun a b ha hb he hg => h b a hb ha (by rwa [Nat.add_comm]) (by rwa [Nat.gcd_comm])

private theorem three_dvd_not_coprime_mod {MOD a b : Nat} (hM3 : MOD % 3 = 0)
    (ha : a % MOD % 3 = 0) (hb : b % MOD % 3 = 0) : a.gcd b ≠ 1 := by
  intro hg
  have ha' : 3 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by
    have := Nat.mod_mod_of_dvd a (Nat.dvd_of_mod_eq_zero hM3); omega)
  have hb' : 3 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr (by
    have := Nat.mod_mod_of_dvd b (Nat.dvd_of_mod_eq_zero hM3); omega)
  have h := Nat.dvd_gcd ha' hb'
  rw [hg] at h
  exact (by decide : ¬ 3 ∣ 1) h

/-- Master exclusion for exact dyadic band `c = shift * m` (`shift = 2 ^ v2`, `MOD = 6 * shift`,
`m` odd, `c ∈ [shift * mLo, shift * mHi)`). -/
theorem even_v2_no_coprime_sum {shift MOD mLo mHi HI : Nat}
    (hshift : 0 < shift) (hshift4 : shift % 4 = 0) (hMOD : MOD = 6 * shift)
    (O C : Nat → SearchTree) (Cm : Nat → Nat → Bool)
    (hCm : ∀ r3 n, r3 < 3 → (C r3).has n = true → Cm r3 n = true)
    (hCov : ∀ n, ProductRep n → n % 2 = 1 → n < HI →
      oddCovered MOD shift mLo mHi O C n = true)
    (hPairs : ∀ ka kb, ka < MOD → kb < MOD → ka % 2 = 1 → kb % 2 = 1 →
      (ka + kb) % (2 * shift) = shift → ¬ (ka % 3 = 0 ∧ kb % 3 = 0) → ka < kb →
      sumPairsOK (Cm ((ka + kb) % 3)) (O ka).values (O kb).values)
    {a b m : Nat}
    (ha : ProductRep a) (hb : ProductRep b) (hm : ProductRep m)
    (hao : a % 2 = 1) (hbo : b % 2 = 1) (hmo : m % 2 = 1)
    (hlo : mLo ≤ m) (hhi : m < mHi) (hlt : shift * m < HI) (hlt_m : m < HI)
    (hg : a.gcd b = 1) : a + b ≠ shift * m := by
  intro he
  have ha_lt : a < HI := by omega
  have hb_lt : b < HI := by omega
  have ha_mem := oddCovered_mem_O (hCov a ha hao ha_lt)
  have hb_mem := oddCovered_mem_O (hCov b hb hbo hb_lt)
  have hc_has := oddCovered_mem_C (hCov m hm hmo hlt_m) hlo hhi
  have hM0 : 0 < MOD := by omega
  have hM3 : MOD % 3 = 0 := by omega
  have hM2s : 2 * shift ∣ MOD := ⟨3, by omega⟩
  have hsum_mod : (a % MOD + b % MOD) % (2 * shift) = shift := by
    have h1 : (a + b) % (2 * shift) = shift := by
      rw [he]
      have hm_eq : m = 2 * (m / 2) + 1 := by omega
      rw [hm_eq, Nat.mul_add, Nat.mul_one, show shift * (2 * (m / 2)) = (2 * shift) * (m / 2) by
        rw [← Nat.mul_assoc, Nat.mul_comm shift 2], Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd a hM2s, Nat.mod_mod_of_dvd b hM2s, ← Nat.add_mod]
    exact h1
  have hn3 : ¬ (a % MOD % 3 = 0 ∧ b % MOD % 3 = 0) :=
    fun h3 => three_dvd_not_coprime_mod hM3 h3.1 h3.2 hg
  have ha_odd_m : a % MOD % 2 = 1 := by
    have := Nat.mod_mod_of_dvd a (⟨3 * shift, by omega⟩ : 2 ∣ MOD); omega
  have hb_odd_m : b % MOD % 2 = 1 := by
    have := Nat.mod_mod_of_dvd b (⟨3 * shift, by omega⟩ : 2 ∣ MOD); omega
  have hne : a % MOD ≠ b % MOD := by
    intro heq
    rw [heq] at hsum_mod
    have h4_2s : 4 ∣ 2 * shift := ⟨shift / 2, by omega⟩
    have h4eq : (b % MOD + b % MOD) % 4 = shift % 4 := by
      rw [← Nat.mod_mod_of_dvd (b % MOD + b % MOD) h4_2s, hsum_mod]
    omega
  have hr3 : (a % MOD + b % MOD) % 3 = (shift * m) % 3 := by
    have h3d : 3 ∣ MOD := Nat.dvd_of_mod_eq_zero hM3
    rw [← he, Nat.add_mod, Nat.mod_mod_of_dvd a h3d, Nat.mod_mod_of_dvd b h3d, ← Nat.add_mod]
  have hcm : Cm ((shift * m) % 3) (a + b) = true := by
    rw [he]; exact hCm _ _ (Nat.mod_lt _ (by decide)) hc_has
  by_cases hkab : a % MOD < b % MOD
  · have hp := hPairs (a % MOD) (b % MOD) (Nat.mod_lt _ hM0) (Nat.mod_lt _ hM0)
      ha_odd_m hb_odd_m hsum_mod hn3 hkab
    rw [hr3] at hp
    exact hp a b ha_mem hb_mem hcm hg
  · have hp := hPairs (b % MOD) (a % MOD) (Nat.mod_lt _ hM0) (Nat.mod_lt _ hM0)
      hb_odd_m ha_odd_m (by rwa [Nat.add_comm]) (fun h => hn3 ⟨h.2, h.1⟩) (by omega)
    rw [Nat.add_comm (b % MOD), hr3] at hp
    exact hp b a hb_mem ha_mem (by rwa [Nat.add_comm]) (by rwa [Nat.gcd_comm])

/-- Exact even-`v2` helper: if `2 ^ v2 ‖ c` and `a + b = c` with `a.gcd b = 1` (`v2 ≥ 1`),
splits into odd `a, b, m` with `c = 2 ^ v2 * m`. -/
theorem even_v2_no_sum_of_div {shift : Nat} (hshift_even : shift % 2 = 0) (_hshift : 0 < shift)
    {a b c : Nat} (hc : c % shift = 0) (hnc : c % (2 * shift) ≠ 0)
    (hg : a.gcd b = 1) (he : a + b = c)
    (hmain : ∀ m, m = c / shift → a % 2 = 1 → b % 2 = 1 → m % 2 = 1 → a + b ≠ shift * m) :
    False := by
  have hm_eq : c = shift * (c / shift) := by
    have := Nat.div_add_mod c shift; omega
  have hmo : (c / shift) % 2 = 1 := by
    by_cases h0 : (c / shift) % 2 = 0
    · have : c % (2 * shift) = 0 := by
        rw [hm_eq, show c / shift = 2 * ((c / shift) / 2) by omega,
          show shift * (2 * ((c / shift) / 2)) = (2 * shift) * ((c / shift) / 2) by
            rw [← Nat.mul_assoc, Nat.mul_comm shift 2], Nat.mul_mod_right]
      exact absurd this hnc
    · omega
  have hce : c % 2 = 0 := by
    rw [hm_eq, Nat.mul_mod, hshift_even, Nat.zero_mul]
  have hao : a % 2 = 1 := by
    by_cases h0 : a % 2 = 0
    · have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero h0
      have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
      have h := Nat.dvd_gcd h2a h2b; rw [hg] at h
      exact absurd h (by decide)
    · omega
  exact hmain (c / shift) rfl hao (by omega) hmo (by omega)

end JSP000780.Finite
