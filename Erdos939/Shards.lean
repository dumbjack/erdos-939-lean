module
public import Erdos939.BoundedPilot

@[expose] public section
namespace JSP000780.Finite

/-- A positive product with fixed fourth-power base. -/
def productsAt (L B5 B6 B7 x : Nat) : List Nat :=
  extend L B7 7 (extend L B6 6 (extend L B5 5 [x^4]))

theorem productsAt_complete {L B4 B5 B6 B7 x y z w : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (h4 : L ≤ (B4+1)^4) (h5 : L ≤ (B5+1)^5)
    (h6 : L ≤ (B6+1)^6) (h7 : L ≤ (B7+1)^7)
    (hlt : x^4*y^5*z^6*w^7 < L) :
    x ≤ B4 ∧ x^4*y^5*z^6*w^7 ∈ productsAt L B5 B6 B7 x := by
  have hx4 := Nat.pow_pos (n:=4) hx
  have hy5 := Nat.pow_pos (n:=5) hy
  have hz6 := Nat.pow_pos (n:=6) hz
  have hw7 := Nat.pow_pos (n:=7) hw
  have hp2 := Nat.mul_pos hx4 hy5
  have hp3 := Nat.mul_pos hp2 hz6
  have hp4 := Nat.mul_pos hp3 hw7
  have hlt3 : x^4*y^5*z^6 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw7) hlt
  have hlt2 : x^4*y^5 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hz6) hlt3
  have hlt1 : x^4 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hy5) hlt2
  have hb4 : x ≤ B4 := base_bound (p:=1) (by decide) h4 (by simpa using hlt1)
  have hb5 := base_bound hx4 h5 hlt2
  have hb6 := base_bound hp2 h6 hlt3
  have hb7 := base_bound hp3 h7 hlt
  exact ⟨hb4, extend_complete (extend_complete (extend_complete (by simp) hb5 hp2 hlt2) hb6 hp3 hlt3) hb7 hp4 hlt⟩

theorem shard_sound (chunks : List (List Nat)) (bs cs : List Nat)
    (hb : bs.Pairwise (· ≤ ·)) (hc : cs.Pairwise (· ≤ ·))
    (h : chunks.all (fun xs => checkRows xs bs cs) = true) :
    ∀ a ∈ chunks.flatten, ∀ b ∈ bs, ∀ c ∈ cs, a.gcd b = 1 → a+b ≠ c := by
  intro a ha
  obtain ⟨xs,hxs,hax⟩ := List.mem_flatten.mp ha
  exact checkRows_sound xs bs cs hb hc (List.all_eq_true.mp h xs hxs) a hax

/-- Coverage of product-representable integers from certified fourth-base slices. -/
theorem cover_slices {L B4 B5 B6 B7 : Nat} {xs : List Nat}
    (h4 : L ≤ (B4+1)^4) (h5 : L ≤ (B5+1)^5)
    (h6 : L ≤ (B6+1)^6) (h7 : L ≤ (B7+1)^7)
    (hcov : ∀ x, x ≤ B4 → (productsAt L B5 B6 B7 x).all (fun n => xs.contains n) = true) :
    ∀ n, ProductRep n → n < L → n ∈ xs := by
  intro n h hlt
  obtain ⟨x,y,z,w,hx,hy,hz,hw,rfl⟩ := h
  obtain ⟨hb,hm⟩ := productsAt_complete hx hy hz hw h4 h5 h6 h7 hlt
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (hcov x hb) _ hm)

#print axioms productsAt_complete
#print axioms shard_sound
#print axioms cover_slices
end JSP000780.Finite
