module
public import Erdos939.Coverage

@[expose] public section
namespace JSP000780.Finite

/-- A positive product of the form `x^5 * y^6 * z^7 * w^8 * t^9`. -/
def ProductRep5 (n : Nat) : Prop :=
  ∃ x y z w t : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧ 0 < t ∧
    n = x^5 * y^6 * z^7 * w^8 * t^9

theorem productRep5_pos {n : Nat} (h : ProductRep5 n) : 0 < n := by
  obtain ⟨x, y, z, w, t, hx, hy, hz, hw, ht, rfl⟩ := h
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.pow_pos hx) (Nat.pow_pos hy)) (Nat.pow_pos hz)) (Nat.pow_pos hw)) (Nat.pow_pos ht)

/-- Enumerate all 5-full product representations below `L` with fixed `x`. -/
def fastAt5 (L B6 B7 B8 B9 x : Nat) : List Nat :=
  if x = 0 then []
  else extendFast L B9 9 (extendFast L B8 8 (extendFast L B7 7 (extendFast L B6 6 [x^5])))

theorem fastAt5_complete {L B5 B6 B7 B8 B9 x y z w t : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (ht : 0 < t)
    (h5 : L ≤ (B5+1)^5) (h6 : L ≤ (B6+1)^6) (h7 : L ≤ (B7+1)^7)
    (h8 : L ≤ (B8+1)^8) (h9 : L ≤ (B9+1)^9)
    (hlt : x^5 * y^6 * z^7 * w^8 * t^9 < L) :
    x ≤ B5 ∧ x^5 * y^6 * z^7 * w^8 * t^9 ∈ fastAt5 L B6 B7 B8 B9 x := by
  have hx5 := Nat.pow_pos (n := 5) hx
  have hy6 := Nat.pow_pos (n := 6) hy
  have hz7 := Nat.pow_pos (n := 7) hz
  have hw8 := Nat.pow_pos (n := 8) hw
  have ht9 := Nat.pow_pos (n := 9) ht
  have hp2 := Nat.mul_pos hx5 hy6
  have hp3 := Nat.mul_pos hp2 hz7
  have hp4 := Nat.mul_pos hp3 hw8
  have hlt4 : x^5 * y^6 * z^7 * w^8 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ ht9) hlt
  have hlt3 : x^5 * y^6 * z^7 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw8) hlt4
  have hlt2 : x^5 * y^6 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hz7) hlt3
  have hlt1 : x^5 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hy6) hlt2
  have hb5 := base_bound (p := 1) (by decide) h5 (by simpa using hlt1)
  have hb6 := base_bound hx5 h6 hlt2
  have hb7 := base_bound hp2 h7 hlt3
  have hb8 := base_bound hp3 h8 hlt4
  have hb9 := base_bound hp4 h9 hlt
  refine ⟨hb5, ?_⟩
  simp only [fastAt5, if_neg (by omega : x ≠ 0)]
  exact extendFast_complete
    (extendFast_complete
      (extendFast_complete
        (extendFast_complete (by simp) hb6 hy hlt2) hb7 hz hlt3) hb8 hw hlt4) hb9 ht hlt

/-- Fix the first two bases `(x, y)` before enumerating `(z, w, t)`. -/
def fastXY5 (L B7 B8 B9 x y : Nat) : List Nat :=
  if x = 0 ∨ y = 0 ∨ L ≤ x^5 * y^6 then []
  else extendFast L B9 9 (extendFast L B8 8 (extendFast L B7 7 [x^5 * y^6]))

theorem fastXY5_complete {L B5 B6 B7 B8 B9 x y z w t : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (ht : 0 < t)
    (h5 : L ≤ (B5+1)^5) (h6 : L ≤ (B6+1)^6) (h7 : L ≤ (B7+1)^7)
    (h8 : L ≤ (B8+1)^8) (h9 : L ≤ (B9+1)^9)
    (hlt : x^5 * y^6 * z^7 * w^8 * t^9 < L) :
    x ≤ B5 ∧ y ≤ B6 ∧ x^5 * y^6 * z^7 * w^8 * t^9 ∈ fastXY5 L B7 B8 B9 x y := by
  have hx5 := Nat.pow_pos (n := 5) hx
  have hy6 := Nat.pow_pos (n := 6) hy
  have hz7 := Nat.pow_pos (n := 7) hz
  have hw8 := Nat.pow_pos (n := 8) hw
  have ht9 := Nat.pow_pos (n := 9) ht
  have hp2 := Nat.mul_pos hx5 hy6
  have hp3 := Nat.mul_pos hp2 hz7
  have hp4 := Nat.mul_pos hp3 hw8
  have hlt4 : x^5 * y^6 * z^7 * w^8 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ ht9) hlt
  have hlt3 : x^5 * y^6 * z^7 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw8) hlt4
  have hlt2 : x^5 * y^6 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hz7) hlt3
  have hlt1 : x^5 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hy6) hlt2
  have hb5 := base_bound (p := 1) (by decide) h5 (by simpa using hlt1)
  have hb6 := base_bound hx5 h6 hlt2
  have hb7 := base_bound hp2 h7 hlt3
  have hb8 := base_bound hp3 h8 hlt4
  have hb9 := base_bound hp4 h9 hlt
  refine ⟨hb5, hb6, ?_⟩
  simp only [fastXY5, if_neg (by omega : ¬ (x = 0 ∨ y = 0 ∨ L ≤ x^5 * y^6))]
  exact extendFast_complete
    (extendFast_complete
      (extendFast_complete (by simp) hb7 hz hlt3) hb8 hw hlt4) hb9 ht hlt

/-- Coverage predicate for 5-full numbers: either divisible by 32 and present in `E`,
or odd and present in its mod-32 residue bucket `O (n % 32)`. -/
def covered5 (E : Nat → Bool) (O : Nat → SearchTree) (n : Nat) : Bool :=
  if n % 32 = 0 then E n else decide (n % 2 = 1) && (O (n % 32)).has n

theorem covered5_cases {E : Nat → Bool} {O : Nat → SearchTree} {n : Nat}
    (h : covered5 E O n = true) :
    (n % 32 = 0 ∧ E n = true) ∨
    (n % 2 = 1 ∧ n ∈ (O (n % 32)).values) := by
  unfold covered5 at h
  split at h
  next he => exact Or.inl ⟨he, h⟩
  next _ =>
    have hh := (Bool.and_eq_true _ _).mp h
    exact Or.inr ⟨of_decide_eq_true hh.1, SearchTree.has_sound _ _ hh.2⟩

theorem fast5_cover_split {E : Nat → Bool} {O : Nat → SearchTree} {L B5 B6 B7 B8 B9 T : Nat}
    (h5 : L ≤ (B5+1)^5) (h6 : L ≤ (B6+1)^6) (h7 : L ≤ (B7+1)^7)
    (h8 : L ≤ (B8+1)^8) (h9 : L ≤ (B9+1)^9)
    (hsmall : ∀ x, x < T → x ≤ B5 → ∀ y, y ≤ B6 → (fastXY5 L B7 B8 B9 x y).all (covered5 E O) = true)
    (hlarge : ∀ x, T ≤ x → x ≤ B5 → (fastAt5 L B6 B7 B8 B9 x).all (covered5 E O) = true) :
    ∀ n, ProductRep5 n → n < L → covered5 E O n = true := by
  intro n h hlt
  obtain ⟨x, y, z, w, t, hx, hy, hz, hw, ht, rfl⟩ := h
  by_cases hxt : x < T
  · obtain ⟨hb5, hb6, hm⟩ := fastXY5_complete hx hy hz hw ht h5 h6 h7 h8 h9 hlt
    exact List.all_eq_true.mp (hsmall x hxt hb5 y hb6) _ hm
  · obtain ⟨hb5, hm⟩ := fastAt5_complete hx hy hz hw ht h5 h6 h7 h8 h9 hlt
    exact List.all_eq_true.mp (hlarge x (by omega) hb5) _ hm

theorem even32_not_coprime {a b : Nat} (ha : a % 32 = 0) (hb : b % 32 = 0) : a.gcd b ≠ 1 := by
  intro hg
  have ha' : 32 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr ha
  have hb' : 32 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr hb
  have h := Nat.dvd_gcd ha' hb'
  rw [hg] at h
  exact (by decide : ¬ 32 ∣ 1) h

theorem odd_residue32 {a : Nat} (h : a % 2 = 1) : a % 32 < 32 ∧ a % 32 % 2 = 1 :=
  ⟨Nat.mod_lt _ (by decide), (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 32)).trans h⟩

theorem residue32_sum (a b c : Nat) (h : a + b = c) (hc : c % 32 = 0) :
    (a % 32 + b % 32) % 32 = 0 := by rw [← Nat.add_mod, h, hc]

theorem residue32_diff (a b c : Nat) (h : a + b = c) (hb : b % 32 = 0) :
    a % 32 = c % 32 := by rw [← h, Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod]

/-- Mod-32 residue exclusion using commutativity so `hs` only covers odd `r < 16`. -/
theorem residue5_no_coprime_sum (E : Nat → Bool) (O : Nat → SearchTree)
    (hs : ∀ r, r < 16 → r % 2 = 1 → sumRows E (O r).values (O (32 - r)).values = true)
    (hd : ∀ r, r < 32 → r % 2 = 1 → diffRows E (O r).values (O r).values = true)
    {a b c : Nat} (ha : covered5 E O a = true) (hb : covered5 E O b = true)
    (hc : covered5 E O c = true) (hap : 0 < a) (hbp : 0 < b) (hg : a.gcd b = 1) : a + b ≠ c := by
  intro he
  rcases covered5_cases ha with ⟨hae, hal⟩ | ⟨hao, hal⟩
  · rcases covered5_cases hb with ⟨hbe, _⟩ | ⟨hbo, hbl⟩
    · exact even32_not_coprime hae hbe hg
    · rcases covered5_cases hc with ⟨hce, _⟩ | ⟨_, hcl⟩
      · omega
      · obtain ⟨hr, hr'⟩ := odd_residue32 hbo
        have hre := residue32_diff b a c (by omega) hae
        have hcl' : c ∈ (O (b % 32)).values := by simpa only [hre] using hcl
        have hsub : c - b = a := by omega
        have hgc : b.gcd c = 1 := by rw [← he, Nat.gcd_add_self_right, Nat.gcd_comm]; exact hg
        exact diffRows_sound (hd _ hr hr') hbl hcl' (by omega) (by simpa [hsub] using hal) hgc
  · rcases covered5_cases hb with ⟨hbe, hbl⟩ | ⟨hbo, hbl⟩
    · rcases covered5_cases hc with ⟨hce, _⟩ | ⟨_, hcl⟩
      · omega
      · obtain ⟨hr, hr'⟩ := odd_residue32 hao
        have hre := residue32_diff a b c he hbe
        have hcl' : c ∈ (O (a % 32)).values := by simpa only [hre] using hcl
        have hsub : c - a = b := by omega
        have hgc : a.gcd c = 1 := by rw [← he, Nat.add_comm, Nat.gcd_add_self_right]; exact hg
        exact diffRows_sound (hd _ hr hr') hal hcl' (by omega) (by simpa [hsub] using hbl) hgc
    · rcases covered5_cases hc with ⟨hce, hcl⟩ | ⟨hco, _⟩
      · obtain ⟨hra, hra'⟩ := odd_residue32 hao
        obtain ⟨hrb, hrb'⟩ := odd_residue32 hbo
        have hsum := residue32_sum a b c he hce
        by_cases hlt : a % 32 < 16
        · have hre : b % 32 = 32 - a % 32 := by omega
          have hbl' : b ∈ (O (32 - a % 32)).values := by simpa only [hre] using hbl
          exact sumRows_sound (hs _ hlt hra') hal hbl' (by simpa [he] using hcl) hg
        · have hblt : b % 32 < 16 := by omega
          have hre : a % 32 = 32 - b % 32 := by omega
          have hal' : a ∈ (O (32 - b % 32)).values := by simpa only [hre] using hal
          have he' : b + a = c := by omega
          have hg' : b.gcd a = 1 := by rw [Nat.gcd_comm]; exact hg
          exact sumRows_sound (hs _ hblt hrb') hbl hal' (by simpa [he'] using hcl) hg'
      · omega

end JSP000780.Finite
