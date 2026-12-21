module
public import Erdos939.Shards

@[expose] public section
namespace JSP000780.Finite

/-- Explicit search tree: soundness of successful lookup needs no ordering assumption. -/
inductive SearchTree where
  | empty
  | node (v : Nat) (left right : SearchTree)

def SearchTree.has (t : SearchTree) (n : Nat) : Bool :=
  match t with
  | .empty => false
  | .node v l r => if n = v then true else if n < v then l.has n else r.has n

def SearchTree.values : SearchTree → List Nat
  | .empty => []
  | .node v l r => l.values ++ [v] ++ r.values

theorem SearchTree.has_sound (t : SearchTree) (n : Nat) (h : t.has n = true) : n ∈ t.values := by
  induction t with
  | empty => simp [SearchTree.has] at h
  | node v l r il ir =>
    simp only [SearchTree.has] at h
    split at h
    next he => simp [SearchTree.values, he]
    next hn =>
      split at h
      next hl => exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (il h))))
      next hr => exact List.mem_append.mpr (Or.inr (ir h))

/-- Generate successive products, stopping once the bound is reached.
This avoids enumerating discarded high powers. -/
def extendAt (L p k : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, b => if p*b^k < L then p*b^k :: extendAt L p k fuel (b+1) else []

theorem extendAt_complete {L p k fuel b x : Nat} (hb : b ≤ x) (hx : x < b+fuel)
    (hlt : p*x^k < L) : p*x^k ∈ extendAt L p k fuel b := by
  induction fuel generalizing b with
  | zero => omega
  | succ fuel ih =>
    have hmono := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hb k)
    have hlt' : p*b^k < L := Nat.lt_of_le_of_lt hmono hlt
    simp only [extendAt, if_pos hlt', List.mem_cons]
    by_cases he : x = b
    · left; simp [he]
    · right; exact ih (by omega) (by omega)

def extendFast (L B k : Nat) (ps : List Nat) : List Nat :=
  ps.flatMap fun p => extendAt L p k B 1

theorem extendFast_complete {L B k p b : Nat} {ps : List Nat}
    (hp : p ∈ ps) (hb : b ≤ B) (hbpos : 0 < b) (hlt : p*b^k < L) :
    p*b^k ∈ extendFast L B k ps :=
  List.mem_flatMap.mpr ⟨p,hp,extendAt_complete (by omega) (by omega) hlt⟩

def fastAt (L B5 B6 B7 x : Nat) : List Nat :=
  if x = 0 then [] else extendFast L B7 7 (extendFast L B6 6 (extendFast L B5 5 [x^4]))

theorem fastAt_complete {L B4 B5 B6 B7 x y z w : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (h4 : L ≤ (B4+1)^4) (h5 : L ≤ (B5+1)^5)
    (h6 : L ≤ (B6+1)^6) (h7 : L ≤ (B7+1)^7)
    (hlt : x^4*y^5*z^6*w^7 < L) :
    x ≤ B4 ∧ x^4*y^5*z^6*w^7 ∈ fastAt L B5 B6 B7 x := by
  have hx4 := Nat.pow_pos (n:=4) hx
  have hy5 := Nat.pow_pos (n:=5) hy
  have hz6 := Nat.pow_pos (n:=6) hz
  have hw7 := Nat.pow_pos (n:=7) hw
  have hp2 := Nat.mul_pos hx4 hy5
  have hp3 := Nat.mul_pos hp2 hz6
  have hlt3 : x^4*y^5*z^6 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw7) hlt
  have hlt2 : x^4*y^5 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hz6) hlt3
  have hlt1 : x^4 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hy5) hlt2
  have hb4 := base_bound (p:=1) (by decide) h4 (by simpa using hlt1)
  have hb5 := base_bound hx4 h5 hlt2
  have hb6 := base_bound hp2 h6 hlt3
  have hb7 := base_bound hp3 h7 hlt
  refine ⟨hb4, ?_⟩
  simp only [fastAt, if_neg (by omega : x ≠ 0)]
  exact extendFast_complete (extendFast_complete (extendFast_complete (by simp) hb5 hy hlt2) hb6 hz hlt3) hb7 hw hlt

/-- Coverage predicate: every candidate is either a multiple of 16 present in E,
 or odd and found in its residue bucket. No assumption of lookup completeness. -/
def covered (E : Nat → Bool) (O : Nat → SearchTree) (n : Nat) : Bool :=
  if n % 16 = 0 then E n else decide (n % 2 = 1) && (O (n % 16)).has n

theorem covered_cases {E : Nat → Bool} {O : Nat → SearchTree} {n : Nat}
    (h : covered E O n = true) :
    (n % 16 = 0 ∧ E n = true) ∨
    (n % 2 = 1 ∧ n ∈ (O (n % 16)).values) := by
  unfold covered at h
  split at h
  next he => exact Or.inl ⟨he,h⟩
  next he =>
    have hh := (Bool.and_eq_true _ _).mp h
    exact Or.inr ⟨of_decide_eq_true hh.1,SearchTree.has_sound _ _ hh.2⟩

theorem fast_cover {E : Nat → Bool} {O : Nat → SearchTree} {L B4 B5 B6 B7 : Nat}
    (h4 : L ≤ (B4+1)^4) (h5 : L ≤ (B5+1)^5)
    (h6 : L ≤ (B6+1)^6) (h7 : L ≤ (B7+1)^7)
    (hcov : ∀ x, x ≤ B4 → (fastAt L B5 B6 B7 x).all (covered E O) = true) :
    ∀ n, ProductRep n → n < L → covered E O n = true := by
  intro n h hlt
  obtain ⟨x,y,z,w,hx,hy,hz,hw,rfl⟩ := h
  obtain ⟨hb,hm⟩ := fastAt_complete hx hy hz hw h4 h5 h6 h7 hlt
  exact List.all_eq_true.mp (hcov x hb) _ hm

def sumRows (E : Nat → Bool) (as bs : List Nat) : Bool :=
  as.all fun a => bs.all fun b => if E (a+b) then decide (a.gcd b ≠ 1) else true

def diffRows (E : Nat → Bool) (as cs : List Nat) : Bool :=
  as.all fun a => cs.all fun c => if a < c then
    if E (c-a) then decide (a.gcd c ≠ 1) else true else true

theorem sumRows_sound {E : Nat → Bool} {as bs : List Nat} (h : sumRows E as bs = true)
    {a b : Nat} (ha : a ∈ as) (hb : b ∈ bs) (he : E (a+b) = true) : a.gcd b ≠ 1 := by
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  simpa [he] using h'

theorem diffRows_sound {E : Nat → Bool} {as cs : List Nat} (h : diffRows E as cs = true)
    {a c : Nat} (ha : a ∈ as) (hc : c ∈ cs) (hlt : a < c) (he : E (c-a) = true) : a.gcd c ≠ 1 := by
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h a ha) c hc
  simpa [hlt,he] using h'

theorem even_not_coprime {a b : Nat} (ha : a % 16 = 0) (hb : b % 16 = 0) : a.gcd b ≠ 1 := by
  intro hg
  have ha' : 16 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr ha
  have hb' : 16 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr hb
  have h := Nat.dvd_gcd ha' hb'
  rw [hg] at h
  exact (by decide : ¬ 16 ∣ 1) h

theorem odd_residue {a : Nat} (h : a % 2 = 1) : a % 16 < 16 ∧ a % 16 % 2 = 1 := by
  exact ⟨Nat.mod_lt _ (by decide), (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 16)).trans h⟩

theorem residue_sum (a b c : Nat) (h : a+b=c) (hc : c % 16 = 0) :
    (a % 16 + b % 16) % 16 = 0 := by rw [← Nat.add_mod, h, hc]

theorem residue_diff (a b c : Nat) (h : a+b=c) (hb : b % 16 = 0) :
    a % 16 = c % 16 := by rw [← h, Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod]

theorem residue_no_coprime_sum (E : Nat → Bool) (O : Nat → SearchTree)
    (hs : ∀ r, r < 16 → r % 2 = 1 → sumRows E (O r).values (O (16-r)).values = true)
    (hd : ∀ r, r < 16 → r % 2 = 1 → diffRows E (O r).values (O r).values = true)
    {a b c : Nat} (ha : covered E O a = true) (hb : covered E O b = true) (hc : covered E O c = true)
    (hap : 0 < a) (hbp : 0 < b) (hg : a.gcd b = 1) : a+b ≠ c := by
  intro he
  rcases covered_cases ha with ⟨hae,hal⟩ | ⟨hao,hal⟩
  · rcases covered_cases hb with ⟨hbe,hbl⟩ | ⟨hbo,hbl⟩
    · exact even_not_coprime hae hbe hg
    · have hco : c % 2 = 1 := by omega
      rcases covered_cases hc with ⟨hce,hcl⟩ | ⟨hco',hcl⟩
      · omega
      · obtain ⟨hr,hr'⟩ := odd_residue hbo
        have hre := residue_diff b a c (by omega) hae
        have hcl' : c ∈ (O (b%16)).values := by simpa only [hre] using hcl
        have hsub : c-b=a := by omega
        have hgc : b.gcd c = 1 := by rw [← he, Nat.gcd_add_self_right, Nat.gcd_comm]; exact hg
        exact diffRows_sound (hd _ hr hr') hbl hcl' (by omega) (by simpa [hsub] using hal) hgc
  · rcases covered_cases hb with ⟨hbe,hbl⟩ | ⟨hbo,hbl⟩
    · have hco : c % 2 = 1 := by omega
      rcases covered_cases hc with ⟨hce,hcl⟩ | ⟨hco',hcl⟩
      · omega
      · obtain ⟨hr,hr'⟩ := odd_residue hao
        have hre := residue_diff a b c he hbe
        have hcl' : c ∈ (O (a%16)).values := by simpa only [hre] using hcl
        have hsub : c-a=b := by omega
        have hgc : a.gcd c = 1 := by rw [← he, Nat.add_comm, Nat.gcd_add_self_right]; exact hg
        exact diffRows_sound (hd _ hr hr') hal hcl' (by omega) (by simpa [hsub] using hbl) hgc
    · rcases covered_cases hc with ⟨hce,hcl⟩ | ⟨hco,hcl⟩
      · obtain ⟨hr,hr'⟩ := odd_residue hao
        obtain ⟨ht,ht'⟩ := odd_residue hbo
        have hsum := residue_sum a b c he hce
        have hre : b % 16 = 16 - a % 16 := by omega
        have hbl' : b ∈ (O (16-a%16)).values := by simpa only [hre] using hbl
        exact sumRows_sound (hs _ hr hr') hal hbl' (by simpa [he] using hcl) hg
      · omega

#print axioms SearchTree.has_sound
#print axioms extendAt_complete
#print axioms fast_cover
#print axioms residue_no_coprime_sum
end JSP000780.Finite
