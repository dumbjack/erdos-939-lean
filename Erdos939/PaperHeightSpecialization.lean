module
public import Erdos939.TargetOAICompatibility
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace JSP000780.Assembly

open OAI.NumberTheory.Beal

/-- Product over primes at least five of order exactly three, as in the paper. -/
def orderThreeProduct (n : ℕ) : ℕ :=
  ∏ p ∈ n.factorization.support.filter (fun p => 5 ≤ p ∧ n.factorization p = 3), p

theorem full_four_order_eq_zero_or_ge_four {n p : ℕ} (hf : Full 4 n) :
    n.factorization p = 0 ∨ 4 ≤ n.factorization p := by
  by_cases hp : p.Prime
  · by_cases hd : p ∣ n
    · exact Or.inr (hf p hp hd)
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)
  · exact Or.inl (Nat.factorization_eq_zero_of_not_prime n hp)

theorem orderThreeProduct_eq_one {a b c : ℕ} (h : PrimitiveSum a b c)
    (ha : Full 4 a) (hb : Full 4 b) (hc : Full 4 c) :
    orderThreeProduct (a*b*c) = 1 := by
  have hno (p : ℕ) : (a*b*c).factorization p ≠ 3 := by
    rw [Nat.factorization_mul (Nat.mul_pos h.a_pos h.b_pos).ne' h.c_pos.ne',
      Nat.factorization_mul h.a_pos.ne' h.b_pos.ne', Finsupp.add_apply, Finsupp.add_apply]
    rcases full_four_order_eq_zero_or_ge_four (p := p) ha with ha' | ha' <;>
      rcases full_four_order_eq_zero_or_ge_four (p := p) hb with hb' | hb' <;>
      rcases full_four_order_eq_zero_or_ge_four (p := p) hc with hc' | hc' <;> omega
  simp [orderThreeProduct, hno]

/-- The product estimate of Theorem 1.2, restricted to positive primitive sums. -/
def PaperHeightBound : Prop :=
  ∀ a b c : ℕ, PrimitiveSum a b c → Full 3 a → Full 3 b → Full 3 c →
    (max a (max b c) : ℝ) <
      (2 : ℝ) ^ (42 : ℕ) * (orderThreeProduct (a*b*c) : ℝ) ^ (17550000 / 4362877 : ℝ)

/-- The precise unproved height input needed by the finite certificate. -/
def FourFullHeight42 : Prop :=
  ∀ a b c : ℕ, PrimitiveSum a b c → Full 4 a → Full 4 b → Full 4 c →
    max a (max b c) < 2^42

theorem four_full_height_of_paper_bound (hpaper : PaperHeightBound) : FourFullHeight42 := by
  intro a b c h ha hb hc
  have hreal := hpaper a b c h (ha.mono (by decide)) (hb.mono (by decide)) (hc.mono (by decide))
  rw [orderThreeProduct_eq_one h ha hb hc] at hreal
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hreal
  exact_mod_cast hreal

end JSP000780.Assembly

#print axioms JSP000780.Assembly.orderThreeProduct_eq_one
#print axioms JSP000780.Assembly.four_full_height_of_paper_bound
