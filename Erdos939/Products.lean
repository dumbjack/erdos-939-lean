module
public import Erdos939.Scan

@[expose] public section
namespace JSP000780.Finite

/-- An exact bounded product enumerator. All positive products strictly below L
are retained; it does not rely on a factorization oracle. -/
def extend (L B k : Nat) (ps : List Nat) : List Nat :=
  (ps.flatMap fun p => (List.range (B+1)).map fun b => p*b^k).filter
    (fun n => decide (0 < n ∧ n < L))

theorem extend_complete {L B k p b : Nat} {ps : List Nat}
    (hp : p ∈ ps) (hb : b ≤ B) (hpos : 0 < p*b^k) (hlt : p*b^k < L) :
    p*b^k ∈ extend L B k ps := by
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true ⟨hpos, hlt⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨p, hp, List.mem_map.mpr ?_⟩
  exact ⟨b, List.mem_range.mpr (by omega), rfl⟩

/-- The base bound follows solely from positivity and a power cutoff. -/
theorem base_bound {L B k p b : Nat} (hp : 0 < p)
    (hcut : L ≤ (B+1)^k) (h : p*b^k < L) : b ≤ B := by
  by_cases hn : b ≤ B
  · exact hn
  · 
    have hb : B+1 ≤ b := by omega
    have hpow := Nat.pow_le_pow_left hb k
    have hmul := Nat.le_mul_of_pos_left (b^k) hp
    omega

def products (L B4 B5 B6 B7 : Nat) : List Nat :=
  extend L B7 7 (extend L B6 6 (extend L B5 5 (extend L B4 4 [1])))

/-- Covers every bounded positive 4/5/6/7-power product. This does not yet
establish the number-theoretic bridge from Full 4 to such a product. -/
theorem products_complete {L B4 B5 B6 B7 x y z w : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (h4 : L ≤ (B4+1)^4) (h5 : L ≤ (B5+1)^5)
    (h6 : L ≤ (B6+1)^6) (h7 : L ≤ (B7+1)^7)
    (hlt : x^4*y^5*z^6*w^7 < L) :
    x^4*y^5*z^6*w^7 ∈ products L B4 B5 B6 B7 := by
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
  have hm1 : x^4 ∈ extend L B4 4 [1] := by
    have hm := extend_complete (p:=1) (ps:=[1]) (by simp) hb4 (by simpa using hx4) (by simpa using hlt1)
    simpa using hm
  exact extend_complete (extend_complete (extend_complete hm1 hb5 hp2 hlt2) hb6 hp3 hlt3) hb7 hp4 hlt

#print axioms extend_complete
#print axioms base_bound
#print axioms products_complete
end JSP000780.Finite
