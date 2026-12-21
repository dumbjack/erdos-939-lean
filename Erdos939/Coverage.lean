module
public import Erdos939.Mask

@[expose] public section
namespace JSP000780.Finite

/-- Fix the first two bases before enumerating the last two. A separate
cutoff test discards impossible partial products. -/
def fastXY (L B6 B7 x y : Nat) : List Nat :=
  if x = 0 ∨ y = 0 ∨ L ≤ x^4*y^5 then []
  else extendFast L B7 7 (extendFast L B6 6 [x^4*y^5])

theorem fastXY_complete {L B4 B5 B6 B7 x y z w : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (h4 : L ≤ (B4+1)^4) (h5 : L ≤ (B5+1)^5)
    (h6 : L ≤ (B6+1)^6) (h7 : L ≤ (B7+1)^7)
    (hlt : x^4*y^5*z^6*w^7 < L) :
    x ≤ B4 ∧ y ≤ B5 ∧ x^4*y^5*z^6*w^7 ∈ fastXY L B6 B7 x y := by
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
  refine ⟨hb4,hb5,?_⟩
  simp only [fastXY, if_neg (by omega : ¬ (x = 0 ∨ y = 0 ∨ L ≤ x^4*y^5))]
  exact extendFast_complete (extendFast_complete (by simp) hb6 hz hlt3) hb7 hw hlt

theorem fast_cover_split {E : Nat → Bool} {O : Nat → SearchTree} {L B4 B5 B6 B7 T : Nat}
    (h4 : L ≤ (B4+1)^4) (h5 : L ≤ (B5+1)^5)
    (h6 : L ≤ (B6+1)^6) (h7 : L ≤ (B7+1)^7)
    (hsmall : ∀ x, x < T → x ≤ B4 → ∀ y, y ≤ B5 → (fastXY L B6 B7 x y).all (covered E O) = true)
    (hlarge : ∀ x, T ≤ x → x ≤ B4 → (fastAt L B5 B6 B7 x).all (covered E O) = true) :
    ∀ n, ProductRep n → n < L → covered E O n = true := by
  intro n h hlt
  obtain ⟨x,y,z,w,hx,hy,hz,hw,rfl⟩ := h
  by_cases ht : x < T
  · obtain ⟨hb4,hb5,hm⟩ := fastXY_complete hx hy hz hw h4 h5 h6 h7 hlt
    exact List.all_eq_true.mp (hsmall x ht hb4 y hb5) _ hm
  · obtain ⟨hb4,hm⟩ := fastAt_complete hx hy hz hw h4 h5 h6 h7 hlt
    exact List.all_eq_true.mp (hlarge x (by omega) hb4) _ hm

#print axioms fastXY_complete
#print axioms fast_cover_split
end JSP000780.Finite
