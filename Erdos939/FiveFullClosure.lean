module
public import Erdos939.Mask51
public import Erdos939.HigherFullExclusion
public import Erdos939.FinalAssembly

@[expose] public section

namespace JSP000780.FiveFullClosure

open JSP000780.Targets JSP000780.Assembly JSP000780.UnconditionalBounds JSP000780.HigherFullBounds

private def q5 (e : ℕ) : ℕ :=
  if e % 5 = 0 then e / 5 else (e - 5) / 5

private def d5 (r e : ℕ) : ℕ :=
  if e % 5 = r then 1 else 0

private lemma exp5_decomp {e : ℕ} (he : e = 0 ∨ 5 ≤ e) :
    5 * q5 e + 6 * d5 1 e + 7 * d5 2 e + 8 * d5 3 e + 9 * d5 4 e = e := by
  unfold q5 d5
  rcases he with rfl | h5
  · decide
  · by_cases h0 : e % 5 = 0
    · simp only [h0, ↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
        show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 4 by decide]
      omega
    · by_cases h1 : e % 5 = 1
      · simp only [h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide,
          show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 4 by decide]
        omega
      · by_cases h2 : e % 5 = 2
        · simp only [h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide]
          omega
        · by_cases h3 : e % 5 = 3
          · simp only [h3, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 4 by decide]
            omega
          · have h4 : e % 5 = 4 := by omega
            simp only [h4, ↓reduceIte, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
              show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide]
            omega

private lemma finset_prod_pow_pos {S : Finset ℕ} {f : ℕ → ℕ} (hS : ∀ p ∈ S, 0 < p) :
    0 < S.prod (fun p => p ^ f p) :=
  Finset.prod_pos fun p hp => Nat.pow_pos (hS p hp)

/-- Every positive 5-full natural number admits a product representation
`x^5 * y^6 * z^7 * w^8 * t^9` with positive integer bases. -/
theorem target_full_five_productRep5 {n : ℕ} (hn : 0 < n) (hf : Full 5 n) :
    JSP000780.Finite.ProductRep5 n := by
  let S := n.factorization.support
  have hSpos : ∀ p ∈ S, 0 < p := fun p hp =>
    (Nat.prime_of_mem_primeFactors (by simpa [S] using hp)).pos
  let x := S.prod (fun p => p ^ q5 (n.factorization p))
  let y := S.prod (fun p => p ^ d5 1 (n.factorization p))
  let z := S.prod (fun p => p ^ d5 2 (n.factorization p))
  let w := S.prod (fun p => p ^ d5 3 (n.factorization p))
  let t := S.prod (fun p => p ^ d5 4 (n.factorization p))
  refine ⟨x, y, z, w, t,
    finset_prod_pow_pos hSpos, finset_prod_pow_pos hSpos,
    finset_prod_pow_pos hSpos, finset_prod_pow_pos hSpos,
    finset_prod_pow_pos hSpos, ?_⟩
  have hfac : n = S.prod (fun p => p ^ n.factorization p) := by
    simpa [Finsupp.prod, S] using (Nat.prod_factorization_pow_eq_self hn.ne').symm
  dsimp only [x, y, z, w, t]
  simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
  conv_lhs => rw [hfac]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hmem : p ∈ n.primeFactors := by simpa [S] using hp
  have h5 : 5 ≤ n.factorization p :=
    hf p (Nat.prime_of_mem_primeFactors hmem) (Nat.dvd_of_mem_primeFactors hmem)
  have hexp := exp5_decomp (Or.inr h5)
  congr 1
  linarith

/-- Pure kernel-checked exclusion of all coprime 5-full sums `a + b = c` with `c < 2 ^ 51`. -/
theorem no_five_full_sum_below_51 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (fa : Full 5 a) (fb : Full 5 b) (fc : Full 5 c)
    (hab : a.Coprime b) (hlt : c < 2 ^ 51) : a + b ≠ c :=
  JSP000780.Finite.mask_bounded_product5_no_coprime_sum51 a b c
    (target_full_five_productRep5 ha fa)
    (target_full_five_productRep5 hb fb)
    (target_full_five_productRep5 hc fc)
    hlt hab

/-- **Unconditional exclusion of all coprime 5-full sums `a + b = c` (`0 < a, b, c`):**
Combines `r23_higher_full_bounds.five_full_c_in_window51` (`c < 2 ^ 51`) with
the kernel-checked `Mask51` finite exclusion (`c < 2 ^ 51`). -/
theorem no_five_full_sum {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b)
    (fa : Full 5 a) (fb : Full 5 b) (fc : Full 5 c) :
    a + b ≠ c := by
  intro he
  have hwin := five_full_c_in_window51 ha hb he hab fa fb fc
  exact no_five_full_sum_below_51 ha hb hc fa fb fc hab hwin.2 he

/-- **Unconditional exclusion of all coprime `r`-full sums for every `r ≥ 5`:**
Combines `no_five_full_sum` (`r = 5`) with `no_higher_powerful_sum_ge_6` (`r ≥ 6`),
unconditionally closing `Target_JSP000780_HigherPowerful` for all `r ≥ 5`. -/
theorem no_higher_powerful_sum_ge_5 {r a b c : ℕ} (hr : 5 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b)
    (fa : Full r a) (fb : Full r b) (fc : Full r c) :
    a + b ≠ c := by
  by_cases hr6 : 6 ≤ r
  · exact no_higher_powerful_sum_ge_6 hr6 ha hb hab fa fb fc
  · have hr5 : r = 5 := by omega
    subst hr5
    exact no_five_full_sum ha hb hc hab fa fb fc

/-- Unconditional reduction of `Target_JSP000780_HigherPowerful` solely to `r = 4`
in `[2 ^ 42, 2 ^ 74)`. -/
theorem higher_powerful_of_r4_window74
    (hr4 : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b →
      2 ^ 42 ≤ c → c < 2 ^ 74 →
      Full 4 a → Full 4 b → Full 4 c → a + b ≠ c) :
    Target_JSP000780_HigherPowerful :=
  higher_powerful_of_r4_window74_and_r5_window51 hr4
    (fun a b c ha hb hab _ _ fa fb fc he =>
      no_five_full_sum ha hb (by omega) hab fa fb fc he)

/-- Unconditional equivalence between `Target_JSP000780_HigherPowerful` and
`Target_JSP000780_FourFull` (given the direct unconditional closure of all `r ≥ 5`). -/
theorem higher_powerful_iff_four_full :
    Target_JSP000780_HigherPowerful ↔ Target_JSP000780_FourFull :=
  ⟨fun h a b c ha hb hc hab fa fb fc => h 4 (by decide) a b c ha hb hc hab fa fb fc,
   fun h => fourFull_implies_higherPowerful h⟩

#print axioms target_full_five_productRep5
#print axioms no_five_full_sum_below_51
#print axioms no_five_full_sum
#print axioms no_higher_powerful_sum_ge_5
#print axioms higher_powerful_of_r4_window74
#print axioms higher_powerful_iff_four_full

end JSP000780.FiveFullClosure
