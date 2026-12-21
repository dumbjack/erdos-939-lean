module
public import Erdos939.Products
public import Erdos939.Pilot

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def ProductRep (n : Nat) : Prop :=
  ∃ x y z w : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧ n = x^4*y^5*z^6*w^7

theorem pilot_covers_products : (products (2^16) 15 9 6 4).all (fun n => pilot.contains n) = true := by decide

theorem pilot_complete {n : Nat} (h : ProductRep n) (hlt : n < 2^16) : n ∈ pilot := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,rfl⟩ := h
  have hm := products_complete (L:=2^16) (B4:=15) (B5:=9) (B6:=6) (B7:=4)
    hx hy hz hw (by decide) (by decide) (by decide) (by decide) hlt
  exact List.contains_iff_mem.mp (List.all_eq_true.mp pilot_covers_products _ hm)

theorem bounded_product_no_coprime_sum (a b c : Nat)
    (ha : ProductRep a) (hb : ProductRep b) (hc : ProductRep c)
    (hlt : c < 2^16) (hg : a.gcd b = 1) : a+b ≠ c := by
  intro he
  have hal : a < 2^16 := by omega
  have hbl : b < 2^16 := by omega
  exact pilot_no_coprime_sum a (pilot_complete ha hal) b (pilot_complete hb hbl)
    c (pilot_complete hc hlt) hg he

#print axioms pilot_covers_products
#print axioms pilot_complete
#print axioms bounded_product_no_coprime_sum
end JSP000780.Finite
