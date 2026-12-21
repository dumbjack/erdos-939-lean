module
public import Erdos939.PosPairFiberFourBounds
public import Erdos939.PairFiberFourBounds
public import Erdos939.SharpFiberFourCore
public import Erdos939.SharpFiberFourBounds
public import Erdos939.FinalAssembly
public import Erdos939.FourFullEffectiveBound
public import OAI.NumberTheory.Beal.Numerics

@[expose] public section

/-!
# Odd-`c` Stratified Cutoff for JSP-000780 (`r31_parallel_push`)

Combines `JSP000780.PosPairOverlap.posPair_sum_master` (at `qPair = 11 / 4`) with certified
`beal_num` lower bounds on `oddRate qPair 4..10` to prove that every coprime `Full 4` triple
`a + b = c` (`0 < a, b`, `2 ^ 50 ≤ c`, `¬ 2 ∣ c`):
1. Satisfies `c * y^2 * z^4 * w^5 * u^7 * t^8 * r^10 < oddB = 32792506922539074408`
   (`2 ^ 6483 ≤ oddB ^ 100`).
2. Has no odd prime factor `p` with `10 ≤ c.factorization p` (since `2 ^ 50 * 3 ^ 10 > oddB`).
3. Lies in one of the 77 explicit `(y, z, w, u, t, xlo, xhi)` families (`37,218` total values of
   `c`, `6` square + `71` non-square).
-/

set_option autoImplicit false

namespace JSP000780.R31

open Real
open JSP000780.Targets JSP000780.SharpFiberFour JSP000780.PairOverlap JSP000780.PosPairOverlap
open JSP000780.UnconditionalBounds
open OAI.NumberTheory.Beal.Cyclic

/-- Strict integer upper bound for odd `c`: `2 ^ 6483 ≤ oddB ^ 100`. -/
def oddB : ℕ := 32792506922539074408

/-- `⌈oddB / 2 ^ 50⌉ = 29126`. -/
def oddK : ℕ := 29126

/-- The 57 odd primes `p ≤ 271` (since `277 ^ 2 = 76729 > 75673`). -/
def oddPrimes271 : List ℕ := [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
    131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
    211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271
  ]

/-- Decidable check that `x` is not divisible by `p ^ 2` for any `p ∈ oddPrimes271`. -/
def sqfree271 (x : ℕ) : Bool :=
  oddPrimes271.all fun p => decide (x % (p * p) ≠ 0)

/-- The 77 surviving `(y, z, w, u, t, xlo, xhi)` families for odd `c ∈ [2 ^ 50, oddB)`. -/
def oddFamilies : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (1, 1, 1, 1, 1, 5793, 75673),
    (3, 1, 1, 1, 1, 1469, 11065),
    (5, 1, 1, 1, 1, 775, 4525),
    (7, 1, 1, 1, 1, 509, 2511),
    (11, 1, 1, 1, 1, 291, 1137),
    (13, 1, 1, 1, 1, 235, 849),
    (15, 1, 1, 1, 1, 197, 661),
    (17, 1, 1, 1, 1, 169, 531),
    (19, 1, 1, 1, 1, 147, 437),
    (21, 1, 1, 1, 1, 129, 367),
    (23, 1, 1, 1, 1, 117, 313),
    (29, 1, 1, 1, 1, 87, 207),
    (31, 1, 1, 1, 1, 81, 185),
    (33, 1, 1, 1, 1, 75, 165),
    (35, 1, 1, 1, 1, 69, 149),
    (37, 1, 1, 1, 1, 65, 135),
    (39, 1, 1, 1, 1, 61, 123),
    (41, 1, 1, 1, 1, 57, 113),
    (43, 1, 1, 1, 1, 53, 103),
    (47, 1, 1, 1, 1, 49, 89),
    (51, 1, 1, 1, 1, 43, 77),
    (53, 1, 1, 1, 1, 41, 71),
    (55, 1, 1, 1, 1, 39, 67),
    (57, 1, 1, 1, 1, 37, 63),
    (59, 1, 1, 1, 1, 37, 59),
    (61, 1, 1, 1, 1, 35, 55),
    (65, 1, 1, 1, 1, 33, 49),
    (67, 1, 1, 1, 1, 31, 47),
    (69, 1, 1, 1, 1, 31, 45),
    (71, 1, 1, 1, 1, 29, 43),
    (73, 1, 1, 1, 1, 29, 41),
    (77, 1, 1, 1, 1, 27, 37),
    (79, 1, 1, 1, 1, 25, 35),
    (83, 1, 1, 1, 1, 25, 33),
    (85, 1, 1, 1, 1, 23, 31),
    (87, 1, 1, 1, 1, 23, 29),
    (89, 1, 1, 1, 1, 23, 29),
    (91, 1, 1, 1, 1, 21, 27),
    (93, 1, 1, 1, 1, 21, 27),
    (95, 1, 1, 1, 1, 21, 25),
    (97, 1, 1, 1, 1, 21, 25),
    (101, 1, 1, 1, 1, 19, 23),
    (103, 1, 1, 1, 1, 19, 21),
    (105, 1, 1, 1, 1, 19, 21),
    (107, 1, 1, 1, 1, 17, 21),
    (109, 1, 1, 1, 1, 17, 19),
    (111, 1, 1, 1, 1, 17, 19),
    (113, 1, 1, 1, 1, 17, 19),
    (115, 1, 1, 1, 1, 17, 17),
    (119, 1, 1, 1, 1, 15, 17),
    (123, 1, 1, 1, 1, 15, 15),
    (127, 1, 1, 1, 1, 15, 15),
    (129, 1, 1, 1, 1, 15, 15),
    (133, 1, 1, 1, 1, 13, 13),
    (137, 1, 1, 1, 1, 13, 13),
    (139, 1, 1, 1, 1, 13, 13),
    (141, 1, 1, 1, 1, 13, 13),
    (151, 1, 1, 1, 1, 11, 11),
    (155, 1, 1, 1, 1, 11, 11),
    (1, 3, 1, 1, 1, 1115, 4853),
    (5, 3, 1, 1, 1, 151, 289),
    (7, 3, 1, 1, 1, 99, 161),
    (11, 3, 1, 1, 1, 57, 73),
    (13, 3, 1, 1, 1, 47, 53),
    (17, 3, 1, 1, 1, 33, 33),
    (1, 5, 1, 1, 1, 519, 1353),
    (3, 5, 1, 1, 1, 133, 197),
    (1, 7, 1, 1, 1, 313, 583),
    (3, 7, 1, 1, 1, 81, 85),
    (1, 11, 1, 1, 1, 159, 187),
    (1, 1, 3, 1, 1, 849, 2801),
    (5, 1, 3, 1, 1, 115, 167),
    (7, 1, 3, 1, 1, 75, 93),
    (1, 1, 5, 1, 1, 347, 605),
    (1, 1, 7, 1, 1, 193, 219),
    (1, 1, 1, 3, 1, 645, 1229),
    (1, 1, 1, 1, 3, 491, 709)
  ]

/-- The 12 squarefree pairwise-coprime empty-gap tuples `(y, z, w, u, t, s)` with
`base * s ^ 4 < 2 ^ 50` and `oddB ≤ base * m * (s + 2) ^ 4`. -/
private def oddMisses : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
    (131, 1, 1, 1, 1, 13),
    (143, 1, 1, 1, 1, 11),
    (145, 1, 1, 1, 1, 11),
    (149, 1, 1, 1, 1, 11),
    (157, 1, 1, 1, 1, 9),
    (159, 1, 1, 1, 1, 9),
    (161, 1, 1, 1, 1, 9),
    (163, 1, 1, 1, 1, 9),
    (165, 1, 1, 1, 1, 9),
    (167, 1, 1, 1, 1, 9),
    (1, 13, 1, 1, 1, 123),
    (3, 1, 5, 1, 1, 87)
  ]

/-- Membership in the union of the 77 surviving odd-`c` families. -/
def InOddFamilies (c : ℕ) : Prop :=
  ∃ y z w u t xlo xhi,
    (y, z, w, u, t, xlo, xhi) ∈ oddFamilies ∧
    ∃ x, xlo ≤ x ∧ x ≤ xhi ∧ x % 2 = 1 ∧ sqfree271 x = true ∧
      x.gcd (y * z * w * u * t) = 1 ∧ c = x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9

/-! ### Certified `beal_num` lower bounds at `qPair = 11 / 4` -/

private lemma one_lt_qPair' : (1 : ℝ) < qPair := by norm_num [qPair]

private lemma oddRate_qPair_4_ge : (0.54619 : ℝ) ≤ oddRate qPair 4 := by
  unfold oddRate qPair Shape.score; beal_num

private lemma oddRate_qPair_5_ge : (0.56634 : ℝ) ≤ oddRate qPair 5 := by
  unfold oddRate qPair Shape.score; beal_num

private lemma oddRate_qPair_6_ge : (0.57719 : ℝ) ≤ oddRate qPair 6 := by
  unfold oddRate qPair Shape.score; beal_num

private lemma oddRate_qPair_7_ge : (0.58369 : ℝ) ≤ oddRate qPair 7 := by
  unfold oddRate qPair Shape.score; beal_num

private lemma oddRate_qPair_8_ge : (0.58790 : ℝ) ≤ oddRate qPair 8 := by
  unfold oddRate qPair Shape.score; beal_num

private lemma oddRate_qPair_9_ge : (0.59078 : ℝ) ≤ oddRate qPair 9 := by
  unfold oddRate qPair Shape.score; beal_num

private lemma oddRate_qPair_10_ge : (0.59284 : ℝ) ≤ oddRate qPair 10 := by
  unfold oddRate qPair Shape.score; beal_num

private lemma arch_le' {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (he : a + b = c) :
    log (sqrt (a : ℝ) + sqrt (b : ℝ)) ≤ log (c : ℝ) / 2 + log 2 / 2 := by
  have hsq : sqrt (a : ℝ) + sqrt (b : ℝ) ≤ sqrt (2 * (c : ℝ)) := by
    rw [le_sqrt (by positivity) (by positivity)]
    have hc_eq : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast he
    nlinarith [sq_sqrt (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
      sq_sqrt (Nat.cast_nonneg b : (0 : ℝ) ≤ b),
      sq_nonneg (sqrt (a : ℝ) - sqrt (b : ℝ))]
  calc log (sqrt (a : ℝ) + sqrt (b : ℝ))
      ≤ log (sqrt (2 * (c : ℝ))) := log_le_log (by positivity) hsq
    _ = log (c : ℝ) / 2 + log 2 / 2 := by
        rw [log_sqrt (by positivity),
          log_mul (by norm_num) (by exact_mod_cast (show c ≠ 0 by omega))]
        ring

private def oddBonusWt (m : ℕ) : ℝ :=
  if m = 5 then 2
  else if m = 6 then 4
  else if m = 7 then 5
  else if m = 8 then 7
  else if m = 9 then 8
  else if 10 ≤ m then 10
  else 0

private lemma oddRate_mul_ge {m : ℕ} (hm : 4 ≤ m) :
    (0.54619 : ℝ) * (m : ℝ) + 0.04619 * oddBonusWt m ≤ oddRate qPair m * (m : ℝ) := by
  rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ 10 ≤ m by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | h10
  · simp only [oddBonusWt, show (4 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 6 by decide,
      show (4 : ℕ) ≠ 7 by decide, show (4 : ℕ) ≠ 8 by decide, show (4 : ℕ) ≠ 9 by decide,
      show ¬ (10 : ℕ) ≤ 4 by decide, ↓reduceIte, Nat.cast_ofNat]
    nlinarith [oddRate_qPair_4_ge]
  · simp only [oddBonusWt, ↓reduceIte, Nat.cast_ofNat]; nlinarith [oddRate_qPair_5_ge]
  · simp only [oddBonusWt, show (6 : ℕ) ≠ 5 by decide, ↓reduceIte, Nat.cast_ofNat]
    nlinarith [oddRate_qPair_6_ge]
  · simp only [oddBonusWt, show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide,
      ↓reduceIte, Nat.cast_ofNat]
    nlinarith [oddRate_qPair_7_ge]
  · simp only [oddBonusWt, show (8 : ℕ) ≠ 5 by decide, show (8 : ℕ) ≠ 6 by decide,
      show (8 : ℕ) ≠ 7 by decide, ↓reduceIte, Nat.cast_ofNat]
    nlinarith [oddRate_qPair_8_ge]
  · simp only [oddBonusWt, show (9 : ℕ) ≠ 5 by decide, show (9 : ℕ) ≠ 6 by decide,
      show (9 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 8 by decide, ↓reduceIte, Nat.cast_ofNat]
    nlinarith [oddRate_qPair_9_ge]
  · have h5 : m ≠ 5 := by omega
    have h6 : m ≠ 6 := by omega
    have h7 : m ≠ 7 := by omega
    have h8 : m ≠ 8 := by omega
    have h9 : m ≠ 9 := by omega
    simp only [oddBonusWt, h5, h6, h7, h8, h9, h10, ↓reduceIte]
    have hr := oddRate_qPair_10_ge.trans (oddRate_mono one_lt_qPair' (by decide) h10)
    have h10r : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h10
    nlinarith

private lemma prod_filter_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    0 < ∏ p ∈ S, p :=
  Finset.prod_pos fun p hp => (hS p hp).pos

private lemma prod_filter_odd {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (h2 : 2 ∉ S) :
    (∏ p ∈ S, p) % 2 = 1 := by
  suffices ¬ 2 ∣ ∏ p ∈ S, p by omega
  intro hd
  obtain ⟨p, hpS, h2p⟩ := Nat.prime_two.prime.exists_mem_finset_dvd hd
  rcases (Nat.dvd_prime (hS p hpS)).mp h2p with h1 | h1
  · omega
  · exact h2 (h1 ▸ hpS)

private lemma prod_filter_sqfree {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp := hS p (Finset.mem_insert_self p s)
    have hs := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    refine Nat.squarefree_mul_iff.mpr ⟨?_, hp.squarefree, ih hs⟩
    exact hp.coprime_iff_not_dvd.mpr fun hd => by
      obtain ⟨q, hqs, hpq⟩ := hp.prime.exists_mem_finset_dvd hd
      rcases (Nat.dvd_prime (hs q hqs)).mp hpq with h1 | h1
      · exact hp.ne_one h1
      · exact hps (h1 ▸ hqs)

private lemma prod_filter_coprime {S T : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (hT : ∀ q ∈ T, Nat.Prime q) (hd : Disjoint S T) :
    Nat.Coprime (∏ p ∈ S, p) (∏ q ∈ T, q) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hd hp (heq ▸ hq)
  exact (hS p hp).coprime_iff_not_dvd.mpr fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq (hS p hp) (hT q hq)).mp h)

private lemma sqfree271_of_squarefree {x : ℕ} (hx : Squarefree x) : sqfree271 x = true := by
  unfold sqfree271
  apply List.all_eq_true.mpr
  intro p hp
  have hp1 : p ≠ 1 := of_decide_eq_true
    (List.all_eq_true.mp (by decide : oddPrimes271.all (fun q => decide (q ≠ 1)) = true) p hp)
  exact decide_eq_true fun h0 => hp1 (Nat.isUnit_iff.mp (hx p (Nat.dvd_of_mod_eq_zero h0)))

private lemma log_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, log (p : ℝ) := by
  rw [Nat.cast_prod, log_prod]
  intro p hp
  exact_mod_cast (hS p hp).ne_zero

private lemma nat_lt_of_log_lt_frac {N num B : ℕ} (hN : 0 < N)
    (hlog : log (N : ℝ) < (num : ℝ) / 100 * log 2) (hB : 2 ^ num ≤ B ^ 100) :
    N < B := by
  have h1 : log ((N ^ 100 : ℕ) : ℝ) < log ((2 ^ num : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, log_pow, log_pow]
    push_cast; linarith
  have h2 : N ^ 100 < 2 ^ num := by
    exact_mod_cast (log_lt_log_iff (by exact_mod_cast Nat.pow_pos hN) (by positivity)).mp h1
  have h3 : N ^ 100 < B ^ 100 := lt_of_lt_of_le h2 hB
  by_contra hge
  exact absurd (Nat.pow_le_pow_left (show B ≤ N by omega) 100) (not_le_of_gt h3)

set_option exponentiation.threshold 20000 in
private lemma pow_le_oddB : 2 ^ 6483 ≤ oddB ^ 100 := by decide

set_option maxHeartbeats 400000 in
/-- Core stratified bound for odd `c ∈ [2 ^ 50, oddB)`: `c` has no prime factor with exponent
`≥ 10`, and `c * y^2 * z^4 * w^5 * u^7 * t^8 < oddB`. -/
theorem odd_c_weighted_bound {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hnc : ¬ 2 ∣ c) (hc50 : 2 ^ 50 ≤ c) :
    let S := c.primeFactors.erase 2
    let x := ∏ p ∈ S.filter (fun p => c.factorization p = 4), p
    let y := ∏ p ∈ S.filter (fun p => c.factorization p = 5), p
    let z := ∏ p ∈ S.filter (fun p => c.factorization p = 6), p
    let w := ∏ p ∈ S.filter (fun p => c.factorization p = 7), p
    let u := ∏ p ∈ S.filter (fun p => c.factorization p = 8), p
    let t := ∏ p ∈ S.filter (fun p => c.factorization p = 9), p
    c = x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9 ∧
    x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧ w % 2 = 1 ∧ u % 2 = 1 ∧ t % 2 = 1 ∧
    0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧ 0 < u ∧ 0 < t ∧
    Squarefree x ∧ Squarefree y ∧ Squarefree z ∧ Squarefree w ∧ Squarefree u ∧ Squarefree t ∧
    y.gcd z = 1 ∧ y.gcd w = 1 ∧ y.gcd u = 1 ∧ y.gcd t = 1 ∧
    z.gcd w = 1 ∧ z.gcd u = 1 ∧ z.gcd t = 1 ∧
    w.gcd u = 1 ∧ w.gcd t = 1 ∧ u.gcd t = 1 ∧
    x.gcd (y * z * w * u * t) = 1 ∧
    c * y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8 < oddB := by
  have hc_pos : 0 < c := by omega
  have hc_ne : c ≠ 0 := by omega
  have hv0 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnc
  have hc42 : 2 ^ 42 ≤ c := le_trans (by decide : 2 ^ 42 ≤ 2 ^ 50) hc50
  set S := c.primeFactors.erase 2
  set S4 := S.filter (fun p => c.factorization p = 4)
  set S5 := S.filter (fun p => c.factorization p = 5)
  set S6 := S.filter (fun p => c.factorization p = 6)
  set S7 := S.filter (fun p => c.factorization p = 7)
  set S8 := S.filter (fun p => c.factorization p = 8)
  set S9 := S.filter (fun p => c.factorization p = 9)
  set S10 := S.filter (fun p => 10 ≤ c.factorization p)
  set x := ∏ p ∈ S4, p
  set y := ∏ p ∈ S5, p
  set z := ∏ p ∈ S6, p
  set w := ∏ p ∈ S7, p
  set u := ∏ p ∈ S8, p
  set t := ∏ p ∈ S9, p
  set r := ∏ p ∈ S10, p
  have hSpr : ∀ p ∈ S, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hS2 : 2 ∉ S := Finset.notMem_erase 2 c.primeFactors
  have h4pr : ∀ p ∈ S4, Nat.Prime p := fun p hp => hSpr p (Finset.mem_of_mem_filter p hp)
  have h5pr : ∀ p ∈ S5, Nat.Prime p := fun p hp => hSpr p (Finset.mem_of_mem_filter p hp)
  have h6pr : ∀ p ∈ S6, Nat.Prime p := fun p hp => hSpr p (Finset.mem_of_mem_filter p hp)
  have h7pr : ∀ p ∈ S7, Nat.Prime p := fun p hp => hSpr p (Finset.mem_of_mem_filter p hp)
  have h8pr : ∀ p ∈ S8, Nat.Prime p := fun p hp => hSpr p (Finset.mem_of_mem_filter p hp)
  have h9pr : ∀ p ∈ S9, Nat.Prime p := fun p hp => hSpr p (Finset.mem_of_mem_filter p hp)
  have h10pr : ∀ p ∈ S10, Nat.Prime p := fun p hp => hSpr p (Finset.mem_of_mem_filter p hp)
  have hx_pos := prod_filter_pos h4pr
  have hy_pos := prod_filter_pos h5pr
  have hz_pos := prod_filter_pos h6pr
  have hw_pos := prod_filter_pos h7pr
  have hu_pos := prod_filter_pos h8pr
  have ht_pos := prod_filter_pos h9pr
  have hr_pos := prod_filter_pos h10pr
  have hsum_ge :
      (0.54619 : ℝ) * log (c : ℝ) +
        0.04619 * (2 * log (y : ℝ) + 4 * log (z : ℝ) + 5 * log (w : ℝ) +
          7 * log (u : ℝ) + 8 * log (t : ℝ) + 10 * log (r : ℝ)) ≤
      ∑ p ∈ S, oddRate qPair (c.factorization p) * (c.factorization p : ℝ) * log (p : ℝ) := by
    have h1 : ∑ p ∈ S, ((0.54619 : ℝ) * (c.factorization p : ℝ) +
        0.04619 * oddBonusWt (c.factorization p)) * log (p : ℝ) ≤
        ∑ p ∈ S, oddRate qPair (c.factorization p) * (c.factorization p : ℝ) * log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := hSpr p hp
      have hdvd := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      exact mul_le_mul_of_nonneg_right (oddRate_mul_ge (fc p hpr hdvd))
        (log_nonneg (by exact_mod_cast hpr.one_le))
    have hbw : ∑ p ∈ S, oddBonusWt (c.factorization p) * log (p : ℝ) =
        2 * log (y : ℝ) + 4 * log (z : ℝ) + 5 * log (w : ℝ) +
          7 * log (u : ℝ) + 8 * log (t : ℝ) + 10 * log (r : ℝ) := by
      have heq : ∀ p ∈ S, oddBonusWt (c.factorization p) * log (p : ℝ) =
          (if c.factorization p = 5 then (2 : ℝ) * log (p : ℝ) else 0) +
          (if c.factorization p = 6 then (4 : ℝ) * log (p : ℝ) else 0) +
          (if c.factorization p = 7 then (5 : ℝ) * log (p : ℝ) else 0) +
          (if c.factorization p = 8 then (7 : ℝ) * log (p : ℝ) else 0) +
          (if c.factorization p = 9 then (8 : ℝ) * log (p : ℝ) else 0) +
          (if 10 ≤ c.factorization p then (10 : ℝ) * log (p : ℝ) else 0) := by
        intro p _
        unfold oddBonusWt
        split_ifs <;> first | omega | ring
      rw [Finset.sum_congr rfl heq]
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
      rw [show (∑ p ∈ S.filter (fun p => c.factorization p = 5), log (p : ℝ)) = log (y : ℝ) from (log_prod_primes h5pr).symm,
          show (∑ p ∈ S.filter (fun p => c.factorization p = 6), log (p : ℝ)) = log (z : ℝ) from (log_prod_primes h6pr).symm,
          show (∑ p ∈ S.filter (fun p => c.factorization p = 7), log (p : ℝ)) = log (w : ℝ) from (log_prod_primes h7pr).symm,
          show (∑ p ∈ S.filter (fun p => c.factorization p = 8), log (p : ℝ)) = log (u : ℝ) from (log_prod_primes h8pr).symm,
          show (∑ p ∈ S.filter (fun p => c.factorization p = 9), log (p : ℝ)) = log (t : ℝ) from (log_prod_primes h9pr).symm,
          show (∑ p ∈ S.filter (fun p => 10 ≤ c.factorization p), log (p : ℝ)) = log (r : ℝ) from (log_prod_primes h10pr).symm]
    have hexp : ∑ p ∈ S, ((0.54619 : ℝ) * (c.factorization p : ℝ) +
        0.04619 * oddBonusWt (c.factorization p)) * log (p : ℝ) =
        (0.54619 : ℝ) * log (c : ℝ) +
        0.04619 * (2 * log (y : ℝ) + 4 * log (z : ℝ) + 5 * log (w : ℝ) +
          7 * log (u : ℝ) + 8 * log (t : ℝ) + 10 * log (r : ℝ)) := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hbw]
      have hsc := sum_odd_primeFactors_log hc_pos
      rw [hv0, Nat.cast_zero, zero_mul, sub_zero] at hsc
      rw [show S = c.primeFactors.erase 2 from rfl, hsc]
    linarith
  have hm := posPair_sum_master ha hb he hab fa fb fc hc42
  rw [hv0] at hm
  simp only [show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≤ 3 by decide, twoGain, ↓reduceIte] at hm
  have harch := arch_le' ha hb he
  set N : ℕ := c * y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8 * r ^ 10
  have hN_pos : 0 < N := by positivity
  have hlogN : log (N : ℝ) = log (c : ℝ) + 2 * log (y : ℝ) + 4 * log (z : ℝ) +
      5 * log (w : ℝ) + 7 * log (u : ℝ) + 8 * log (t : ℝ) + 10 * log (r : ℝ) := by
    simp only [N, Nat.cast_mul, Nat.cast_pow]
    repeat rw [log_mul (by positivity) (by positivity)]
    repeat rw [log_pow]
    push_cast; ring
  have hN_lt : N < oddB := by
    apply nat_lt_of_log_lt_frac hN_pos _ pow_le_oddB
    have hl2 := Real.log_two_gt_d9
    push_cast; nlinarith
  have hS10_empty : S10 = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpr := h10pr p hp
    have hp2 : p ≠ 2 := fun h => hS2 (h ▸ Finset.mem_of_mem_filter p hp)
    have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    have hpr_le : p ≤ r := Nat.le_of_dvd hr_pos (Finset.dvd_prod_of_mem _ hp)
    have h1 : 2 ^ 50 * 3 ^ 10 ≤ N := by
      have hmid : 1 ≤ y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8 :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hcr : 2 ^ 50 * 3 ^ 10 ≤ c * r ^ 10 :=
        Nat.mul_le_mul hc50 (Nat.pow_le_pow_left (by omega) 10)
      calc 2 ^ 50 * 3 ^ 10 ≤ c * r ^ 10 := hcr
        _ = c * 1 * r ^ 10 := by ring
        _ ≤ c * (y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8) * r ^ 10 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmid)
        _ = N := by simp only [N]; ring
    have h2 : oddB < 2 ^ 50 * 3 ^ 10 := by decide
    omega
  have hr1 : r = 1 := by simp [r, hS10_empty]
  have hN_eq : c * y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8 = N := by simp [N, hr1]
  have hfac : c = x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9 := by
    have hbase : c = ∏ p ∈ S, p ^ c.factorization p := by
      have h0 := (Nat.prod_factorization_pow_eq_self hc_ne).symm
      rw [Finsupp.prod, Nat.support_factorization] at h0
      have h2nmem : 2 ∉ c.primeFactors := fun h => hnc (Nat.dvd_of_mem_primeFactors h)
      exact h0.trans (congrArg (fun T => ∏ p ∈ T, p ^ c.factorization p) (Finset.erase_eq_of_notMem h2nmem).symm)
    have hS_eq : S = S4 ∪ S5 ∪ S6 ∪ S7 ∪ S8 ∪ S9 := by
      ext p
      simp only [Finset.mem_union, S4, S5, S6, S7, S8, S9, Finset.mem_filter]
      constructor
      · intro hp
        have hge4 := fc p (hSpr p hp) (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
        have hlt10 : c.factorization p < 10 := by
          by_contra h10
          have : p ∈ S10 := Finset.mem_filter.mpr ⟨hp, by omega⟩
          rw [hS10_empty] at this; exact Finset.notMem_empty p this
        have hcs : c.factorization p = 4 ∨ c.factorization p = 5 ∨ c.factorization p = 6 ∨
            c.factorization p = 7 ∨ c.factorization p = 8 ∨ c.factorization p = 9 := by omega
        rcases hcs with e | e | e | e | e | e <;> tauto
      · rintro (((((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hd45 : Disjoint S4 S5 := Finset.disjoint_filter.mpr fun _ _ a b => by omega
    have hd6 : Disjoint (S4 ∪ S5) S6 := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [Finset.mem_union, S4, S5, S6, Finset.mem_filter] at h1 h2; omega
    have hd7 : Disjoint (S4 ∪ S5 ∪ S6) S7 := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [Finset.mem_union, S4, S5, S6, S7, Finset.mem_filter] at h1 h2; omega
    have hd8 : Disjoint (S4 ∪ S5 ∪ S6 ∪ S7) S8 := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [Finset.mem_union, S4, S5, S6, S7, S8, Finset.mem_filter] at h1 h2; omega
    have hd9 : Disjoint (S4 ∪ S5 ∪ S6 ∪ S7 ∪ S8) S9 := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [Finset.mem_union, S4, S5, S6, S7, S8, S9, Finset.mem_filter] at h1 h2; omega
    have mkpow : ∀ (k : ℕ) (Sk : Finset ℕ), Sk = S.filter (fun p => c.factorization p = k) →
        ∏ p ∈ Sk, p ^ c.factorization p = (∏ p ∈ Sk, p) ^ k := fun k Sk hSk => by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun p hp => by
        rw [hSk] at hp; rw [(Finset.mem_filter.mp hp).2]
    refine hbase.trans ?_
    refine (congrArg (fun T => ∏ p ∈ T, p ^ c.factorization p) hS_eq).trans ?_
    rw [Finset.prod_union hd9, Finset.prod_union hd8, Finset.prod_union hd7,
      Finset.prod_union hd6, Finset.prod_union hd45]
    rw [mkpow 4 S4 rfl, mkpow 5 S5 rfl, mkpow 6 S6 rfl, mkpow 7 S7 rfl, mkpow 8 S8 rfl,
      mkpow 9 S9 rfl]
  have hcop : ∀ {k1 k2 : ℕ}, k1 ≠ k2 →
      Nat.Coprime (∏ p ∈ S.filter (fun p => c.factorization p = k1), p)
        (∏ p ∈ S.filter (fun p => c.factorization p = k2), p) := fun hk =>
    prod_filter_coprime (fun p hp => hSpr p (Finset.mem_of_mem_filter p hp))
      (fun p hp => hSpr p (Finset.mem_of_mem_filter p hp))
      (Finset.disjoint_filter.mpr fun _ _ a b => hk (a.symm.trans b))
  refine ⟨hfac,
    prod_filter_odd h4pr (fun h => hS2 (Finset.mem_of_mem_filter 2 h)),
    prod_filter_odd h5pr (fun h => hS2 (Finset.mem_of_mem_filter 2 h)),
    prod_filter_odd h6pr (fun h => hS2 (Finset.mem_of_mem_filter 2 h)),
    prod_filter_odd h7pr (fun h => hS2 (Finset.mem_of_mem_filter 2 h)),
    prod_filter_odd h8pr (fun h => hS2 (Finset.mem_of_mem_filter 2 h)),
    prod_filter_odd h9pr (fun h => hS2 (Finset.mem_of_mem_filter 2 h)),
    hx_pos, hy_pos, hz_pos, hw_pos, hu_pos, ht_pos,
    prod_filter_sqfree h4pr, prod_filter_sqfree h5pr, prod_filter_sqfree h6pr,
    prod_filter_sqfree h7pr, prod_filter_sqfree h8pr, prod_filter_sqfree h9pr,
    hcop (by decide), hcop (by decide), hcop (by decide), hcop (by decide),
    hcop (by decide), hcop (by decide), hcop (by decide),
    hcop (by decide), hcop (by decide), hcop (by decide),
    ((((hcop (by decide)).mul_right (hcop (by decide))).mul_right
      (hcop (by decide))).mul_right (hcop (by decide))).mul_right (hcop (by decide)),
    hN_eq ▸ hN_lt⟩

private def checkTuple (y z w u t : ℕ) : Bool :=
  let m := y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8
  if m ≥ oddK || !sqfree271 y || !sqfree271 z || !sqfree271 w || !sqfree271 u || !sqfree271 t ||
     decide (y.gcd z ≠ 1) || decide (y.gcd w ≠ 1) || decide (y.gcd u ≠ 1) || decide (y.gcd t ≠ 1) ||
     decide (z.gcd w ≠ 1) || decide (z.gcd u ≠ 1) || decide (z.gcd t ≠ 1) ||
     decide (w.gcd u ≠ 1) || decide (w.gcd t ≠ 1) || decide (u.gcd t ≠ 1) then true
  else
    let base := y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9
    let hi := base * m
    match oddFamilies.find? (fun f =>
      decide (f.1 = y ∧ f.2.1 = z ∧ f.2.2.1 = w ∧ f.2.2.2.1 = u ∧ f.2.2.2.2.1 = t)) with
    | some (_, _, _, _, _, xlo, xhi) =>
      decide (xlo ≥ 3 ∧ xlo % 2 = 1 ∧ xhi % 2 = 1 ∧
        base * (xlo - 2) ^ 4 < 2 ^ 50 ∧ oddB ≤ hi * (xhi + 2) ^ 4)
    | none =>
      match oddMisses.find? (fun f =>
        decide (f.1 = y ∧ f.2.1 = z ∧ f.2.2.1 = w ∧ f.2.2.2.1 = u ∧ f.2.2.2.2.1 = t)) with
      | some (_, _, _, _, _, s) =>
        decide (s % 2 = 1 ∧ base * s ^ 4 < 2 ^ 50 ∧ oddB ≤ hi * (s + 2) ^ 4)
      | none => false

private lemma all_tuples_ok :
    (List.range' 0 85).all (fun iy =>
      let y := 2 * iy + 1
      ([1, 3, 5, 7, 9, 11, 13].all fun z =>
        ([1, 3, 5, 7].all fun w =>
          ([1, 3].all fun u =>
            ([1, 3].all fun t => checkTuple y z w u t))))) = true := by decide

/-- **Main `OddCutoff` theorem:** every coprime `Full 4` sum `a + b = c` (`0 < a, b`, `2 ^ 50 ≤ c`)
with `¬ 2 ∣ c` belongs to one of the 77 explicit families in `oddFamilies`. -/
theorem odd_c_in_families {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hnc : ¬ 2 ∣ c) (hc50 : 2 ^ 50 ≤ c) :
    InOddFamilies c := by
  have h := odd_c_weighted_bound ha hb he hab fa fb fc hnc hc50
  dsimp only at h
  obtain ⟨hfac, hxo, hyo, hzo, hwo, huo, hto, hx_pos, hy_pos, hz_pos, hw_pos, hu_pos, ht_pos,
    hxsf, hysf, hzsf, hwsf, husf, htsf, hyz, hyw, hyu, hyt, hzw, hzu, hzt, hwu, hwt, hut,
    hxrest, hlt⟩ := h
  set S := c.primeFactors.erase 2
  set x := ∏ p ∈ S.filter (fun p => c.factorization p = 4), p
  set y := ∏ p ∈ S.filter (fun p => c.factorization p = 5), p
  set z := ∏ p ∈ S.filter (fun p => c.factorization p = 6), p
  set w := ∏ p ∈ S.filter (fun p => c.factorization p = 7), p
  set u := ∏ p ∈ S.filter (fun p => c.factorization p = 8), p
  set t := ∏ p ∈ S.filter (fun p => c.factorization p = 9), p
  set m := y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8
  have hKB : oddB ≤ 2 ^ 50 * oddK := by decide
  have hm_lt : m < oddK := by
    have h1 : 2 ^ 50 * m < 2 ^ 50 * oddK := by
      have h2 : 2 ^ 50 * m ≤ c * y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8 := by
        calc 2 ^ 50 * m ≤ c * m := Nat.mul_le_mul_right m hc50
          _ = c * y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8 := by simp only [m]; ring
      exact lt_of_lt_of_le (lt_of_le_of_lt h2 hlt) hKB
    exact Nat.lt_of_mul_lt_mul_left h1
  have hy_lt : y < 171 := by
    by_contra hge
    have h1 : 171 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : y ^ 2 ≤ m := by
      have : y ^ 2 * 1 ≤ y ^ 2 * (z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8) :=
        Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
      simpa [m, mul_assoc] using this
    have h3 : oddK ≤ 171 ^ 2 := by decide
    omega
  have hz_lt : z < 15 := by
    by_contra hge
    have h1 : 15 ^ 4 ≤ z ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : z ^ 4 ≤ m := by
      have : z ^ 4 * 1 ≤ z ^ 4 * (y ^ 2 * w ^ 5 * u ^ 7 * t ^ 8) :=
        Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
      simpa [m, mul_assoc, mul_left_comm, mul_comm] using this
    have h3 : oddK ≤ 15 ^ 4 := by decide
    omega
  have hw_lt : w < 9 := by
    by_contra hge
    have h1 : 9 ^ 5 ≤ w ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h2 : w ^ 5 ≤ m := by
      have : w ^ 5 * 1 ≤ w ^ 5 * (y ^ 2 * z ^ 4 * u ^ 7 * t ^ 8) :=
        Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
      simpa [m, mul_assoc, mul_left_comm, mul_comm] using this
    have h3 : oddK ≤ 9 ^ 5 := by decide
    omega
  have hu_lt : u < 5 := by
    by_contra hge
    have h1 : 5 ^ 7 ≤ u ^ 7 := Nat.pow_le_pow_left (by omega) 7
    have h2 : u ^ 7 ≤ m := by
      have : u ^ 7 * 1 ≤ u ^ 7 * (y ^ 2 * z ^ 4 * w ^ 5 * t ^ 8) :=
        Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
      simpa [m, mul_assoc, mul_left_comm, mul_comm] using this
    have h3 : oddK ≤ 5 ^ 7 := by decide
    omega
  have ht_lt : t < 5 := by
    by_contra hge
    have h1 : 5 ^ 8 ≤ t ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have h2 : t ^ 8 ≤ m := by
      have : 1 * t ^ 8 ≤ (y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7) * t ^ 8 :=
        Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
      simpa [m] using this
    have h3 : oddK ≤ 5 ^ 8 := by decide
    omega
  have hiy : y / 2 ∈ List.range' 0 85 := List.mem_range'_1.mpr (by omega)
  have hzm : z ∈ [1, 3, 5, 7, 9, 11, 13] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hwm : w ∈ [1, 3, 5, 7] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hum : u ∈ [1, 3] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have htm : t ∈ [1, 3] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hchk : checkTuple y z w u t = true := by
    have h1 := List.all_eq_true.mp all_tuples_ok (y / 2) hiy
    rw [show 2 * (y / 2) + 1 = y by omega] at h1
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h1 z hzm) w hwm) u hum) t htm
  set base := y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9
  have hc_base : c = base * x ^ 4 := by rw [hfac]; simp only [base]; ring
  have hlo_c : 2 ^ 50 ≤ base * x ^ 4 := hc_base ▸ hc50
  have hhi_c : base * m * x ^ 4 < oddB := by
    have : base * m * x ^ 4 = c * y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8 := by
      rw [hc_base]; simp only [m]; ring
    omega
  unfold checkTuple at hchk
  dsimp only at hchk
  have hcf : (decide (oddK ≤ y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8) ||
      !sqfree271 y || !sqfree271 z || !sqfree271 w || !sqfree271 u || !sqfree271 t ||
      decide (y.gcd z ≠ 1) || decide (y.gcd w ≠ 1) || decide (y.gcd u ≠ 1) || decide (y.gcd t ≠ 1) ||
      decide (z.gcd w ≠ 1) || decide (z.gcd u ≠ 1) || decide (z.gcd t ≠ 1) ||
      decide (w.gcd u ≠ 1) || decide (w.gcd t ≠ 1) || decide (u.gcd t ≠ 1)) = false := by
    simp [show ¬ oddK ≤ y ^ 2 * z ^ 4 * w ^ 5 * u ^ 7 * t ^ 8 from by omega,
      sqfree271_of_squarefree hysf, sqfree271_of_squarefree hzsf, sqfree271_of_squarefree hwsf,
      sqfree271_of_squarefree husf, sqfree271_of_squarefree htsf,
      hyz, hyw, hyu, hyt, hzw, hzu, hzt, hwu, hwt, hut]
  simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hchk
  cases hfind : oddFamilies.find? (fun f =>
      decide (f.1 = y ∧ f.2.1 = z ∧ f.2.2.1 = w ∧ f.2.2.2.1 = u ∧ f.2.2.2.2.1 = t)) with
  | none =>
    rw [hfind] at hchk
    cases hmfind : oddMisses.find? (fun f =>
        decide (f.1 = y ∧ f.2.1 = z ∧ f.2.2.1 = w ∧ f.2.2.2.1 = u ∧ f.2.2.2.2.1 = t)) with
    | none => rw [hmfind] at hchk; simp at hchk
    | some g =>
      rcases g with ⟨gy, gz, gw, gu, gt, s⟩
      rw [hmfind] at hchk
      simp only [decide_eq_true_eq] at hchk
      obtain ⟨hso, hlo_s, hhi_s⟩ := hchk
      change base * s ^ 4 < 2 ^ 50 at hlo_s
      change oddB ≤ base * m * (s + 2) ^ 4 at hhi_s
      rcases (show x ≤ s ∨ s + 2 ≤ x by omega) with hxs | hxs
      · have := Nat.mul_le_mul_left base (Nat.pow_le_pow_left hxs 4); omega
      · have := Nat.mul_le_mul_left (base * m) (Nat.pow_le_pow_left hxs 4); omega
  | some f =>
    rcases f with ⟨fy, fz, fw, fu, ft, xlo, xhi⟩
    have hfmem := List.mem_of_find?_eq_some hfind
    have hfpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hfpred
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hfpred
    rw [hfind] at hchk
    simp only [decide_eq_true_eq] at hchk
    obtain ⟨hxlo3, hxlo_o, hxhi_o, hlo_ok, hhi_ok⟩ := hchk
    change base * (xlo - 2) ^ 4 < 2 ^ 50 at hlo_ok
    change oddB ≤ base * m * (xhi + 2) ^ 4 at hhi_ok
    have hxlo : xlo ≤ x := by
      by_contra hlt_x
      have := Nat.mul_le_mul_left base (Nat.pow_le_pow_left (show x ≤ xlo - 2 by omega) 4)
      omega
    have hxhi : x ≤ xhi := by
      by_contra hgt_x
      have := Nat.mul_le_mul_left (base * m) (Nat.pow_le_pow_left (show xhi + 2 ≤ x by omega) 4)
      omega
    exact ⟨y, z, w, u, t, xlo, xhi, hfmem, x, hxlo, hxhi, hxo, sqfree271_of_squarefree hxsf, hxrest, hfac⟩

end JSP000780.R31
