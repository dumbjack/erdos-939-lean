module
public import Erdos939.FinalAssembly
public import Erdos939.Mask50Closure
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Square-Parity Partition & Quadratic-Residue Subgroup Helpers (`r31_parallel_push`)

Provides:
1. `Full 4` splitting under coprime factorizations, square-root reduction (`Full 4 (s^2)` →
   `s = u^2 * v^3`), and `a = 2^va * ao` decomposition into `a_sq`, `a_2sq`, `a_ns`.
2. Algebraic elimination reductions for the two degenerate `(c, b, a)` parity classes:
   - **Case 1** (`c = X^2`, `b = Y^2`, `2 ∣ a`): factors `X^2 - Y^2 = a` into coprime odd `Full 4`
     `u, w` and `k ≥ 2` with `X = u + 2^k * w` and `Y = |u - 2^k * w|`.
   - **Case 2** (`c = X^2`, `a = Z^2`, `b` odd): factors `X^2 - Z^2 = b` into coprime odd `Full 4`
     `p < q` with `p % 8 = q % 8` and `p + q = 2 * X`.
3. Quadratic-residue subgroup restrictions + divisor-witness corollaries (no primality proofs
   needed in the pure-kernel sieve):
   - `b = X^2 - 2 * Z^2` (`b` odd, `b.Coprime X`, `b.Coprime Z`) → `∀ d ∣ b, d % 8 = 1 ∨ d % 8 = 7`.
   - `c = Y^2 + Z^2` (`c` odd, `c.Coprime Y`, `c.Coprime Z`) → `∀ d ∣ c, d % 4 = 1`.
   - `c = Y^2 + 2 * Z^2` (`c` odd, `c.Coprime Y`, `c.Coprime Z`) → `∀ d ∣ c, d % 8 = 1 ∨ d % 8 = 3`.
-/

set_option autoImplicit false

namespace JSP000780.R31

open JSP000780.Targets

/-! ### Basic `Full` and `IsSquare` helpers -/

theorem full_four_of_dvd_coprime {m n : ℕ}
    (hcop : m.Coprime n) (hfull : Full 4 (m * n)) : Full 4 m := by
  intro p hp hpm
  have hfac := Nat.factorization_mul_apply_of_coprime hcop (p := p)
  have hnp : ¬ p ∣ n := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm h)
  have hzero : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnp
  have hle := hfull p hp (dvd_mul_of_dvd_left hpm n)
  omega

theorem not_full_four_sq_of_prime_one {p Y : ℕ} (hp : p.Prime) (hY : 0 < Y)
    (hd1 : p ∣ Y) (hd2 : ¬ p * p ∣ Y) : ¬ Full 4 (Y ^ 2) := by
  intro hf
  have hle := hf p hp (dvd_pow hd1 (by decide : 2 ≠ 0))
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
  have hv2 : 2 ≤ Y.factorization p := by omega
  have hpd := (hp.pow_dvd_iff_le_factorization hY.ne').mpr hv2
  exact hd2 (by simpa [sq] using hpd)

theorem twoFull_rep {s : ℕ} (hs : 0 < s)
    (h2 : ∀ p : ℕ, p.Prime → p ∣ s → 2 ≤ s.factorization p) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ s = u ^ 2 * v ^ 3 := by
  set S := s.primeFactors
  set v := ∏ p ∈ S.filter (fun p => s.factorization p % 2 = 1), p
  set u := ∏ p ∈ S, p ^ (if s.factorization p % 2 = 1 then (s.factorization p - 3) / 2
                         else s.factorization p / 2)
  have hu : 0 < u := Finset.prod_pos fun p hp =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
  have hv : 0 < v := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).pos
  refine ⟨u, v, hu, hv, ?_⟩
  have hbase := (Nat.prod_factorization_pow_eq_self hs.ne').symm
  rw [Finsupp.prod, Nat.support_factorization] at hbase
  have hv_eq : v ^ 3 = ∏ p ∈ S, p ^ (if s.factorization p % 2 = 1 then 3 else 0) := by
    rw [← Finset.prod_pow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs <;> simp
  have hu_eq : u ^ 2 = ∏ p ∈ S, p ^ (if s.factorization p % 2 = 1 then s.factorization p - 3
      else s.factorization p) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul]
    congr 1
    split_ifs <;> omega
  rw [hu_eq, hv_eq, ← Finset.prod_mul_distrib]
  refine Eq.trans hbase ?_
  refine Finset.prod_congr rfl fun p hp => ?_
  have hge := h2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  rw [← pow_add]
  congr 1
  split_ifs <;> omega

theorem full_four_sq_rep {s : ℕ} (hs : 0 < s) (hfull : Full 4 (s ^ 2)) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ s = u ^ 2 * v ^ 3 := by
  refine twoFull_rep hs fun p hp hps => ?_
  have hle := hfull p hp (dvd_pow hps (by decide : 2 ≠ 0))
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
  omega

theorem two_adic_decomp {a : ℕ} (ha : 0 < a) (h2a : 2 ∣ a) (fa : Full 4 a) :
    ∃ v u : ℕ, 4 ≤ v ∧ 0 < u ∧ u % 2 = 1 ∧ a = 2 ^ v * u ∧ Full 4 u ∧
      ((v % 2 = 0 ∧ (∃ t, u = t ^ 2) ∧ (∃ z, a = z ^ 2)) ∨
       (v % 2 = 1 ∧ (∃ t, u = t ^ 2) ∧ (∃ z, a = 2 * z ^ 2)) ∨
       (¬ ∃ t, u = t ^ 2)) := by
  set v := a.factorization 2
  set u := a / 2 ^ v
  have hv4 : 4 ≤ v := fa 2 Nat.prime_two h2a
  have hdvd : 2 ^ v ∣ a := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl
  have hmul : 2 ^ v * u = a := Nat.mul_div_cancel' hdvd
  have hu0 : 0 < u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
  have h2nu : ¬ 2 ∣ u := by
    rintro ⟨t, ht⟩
    have hd1 : 2 ^ (v + 1) ∣ a := ⟨t, by rw [← hmul, ht]; ring⟩
    have := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp hd1
    omega
  have huo : u % 2 = 1 := by omega
  have hcop : (2 ^ v).Coprime u :=
    Nat.Coprime.pow_left v (Nat.prime_two.coprime_iff_not_dvd.mpr h2nu)
  have hfu : Full 4 u := full_four_of_dvd_coprime hcop.symm (by rw [mul_comm, hmul]; exact fa)
  refine ⟨v, u, hv4, hu0, huo, hmul.symm, hfu, ?_⟩
  by_cases hsq : ∃ t, u = t ^ 2
  · obtain ⟨t, ht⟩ := hsq
    rcases Nat.even_or_odd v with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨by omega, ⟨t, ht⟩, ⟨2 ^ k * t, by rw [← hmul, ht, hk]; ring⟩⟩
    · exact Or.inr (Or.inl ⟨by omega, ⟨t, ht⟩, ⟨2 ^ k * t, by rw [← hmul, ht, hk]; ring⟩⟩)
  · exact Or.inr (Or.inr hsq)

/-! ### Case 1: `a + Y^2 = X^2` with `2 ∣ a` and `¬ 2 ∣ c` -/

private theorem odd_sq_odd {n : ℕ} (h : n ^ 2 % 2 = 1) : n % 2 = 1 := by
  by_contra ho
  have : (n ^ 2) % 2 = 0 := by rw [sq, Nat.mul_mod, show n % 2 = 0 by omega]
  omega

private theorem split_even_odd_factor {a p q : ℕ}
    (hp : 0 < p) (_hq : 0 < q) (hpq : p.Coprime q) (ha : a = 4 * p * q)
    (fa : Full 4 a) (h4p : 4 ∣ p) (hqo : q % 2 = 1) :
    ∃ k w : ℕ, 2 ≤ k ∧ 0 < w ∧ w % 2 = 1 ∧ q.gcd w = 1 ∧ Full 4 q ∧ Full 4 w ∧ p = 2 ^ k * w := by
  set k := p.factorization 2
  set w := p / 2 ^ k
  have hk2 : 2 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization hp.ne').mp (by simpa using h4p)
  have hdvd : 2 ^ k ∣ p := (Nat.prime_two.pow_dvd_iff_le_factorization hp.ne').mpr le_rfl
  have hmul : 2 ^ k * w = p := Nat.mul_div_cancel' hdvd
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
  have h2nw : ¬ 2 ∣ w := by
    rintro ⟨t, ht⟩
    have hd1 : 2 ^ (k + 1) ∣ p := ⟨t, by rw [← hmul, ht]; ring⟩
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hp.ne').mp hd1
    omega
  have hwo : w % 2 = 1 := by omega
  have h2q : (2 : ℕ).Coprime q := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hqcop_4p : q.Coprime (4 * p) :=
    (show q.Coprime (2 ^ 2) from h2q.symm.pow_right 2).mul_right hpq.symm
  have hfq : Full 4 q := full_four_of_dvd_coprime hqcop_4p (by rw [mul_comm, ← ha]; exact fa)
  have hw_cop_2 : w.Coprime (2 ^ (k + 2)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2nw).symm.pow_right (k + 2)
  have hw_cop_q : w.Coprime q := by
    rw [← hmul] at hpq
    exact (Nat.coprime_mul_iff_left.mp hpq).2
  have ha_eq : w * (2 ^ (k + 2) * q) = a := by rw [ha, ← hmul]; ring
  have hfw : Full 4 w := full_four_of_dvd_coprime (hw_cop_2.mul_right hw_cop_q) (ha_eq.symm ▸ fa)
  exact ⟨k, w, hk2, hw0, hwo, hw_cop_q.symm, hfq, hfw, hmul.symm⟩

theorem case1_sq_sq_factor {a b c X Y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (h2a : 2 ∣ a) (hbY : b = Y ^ 2) (hcX : c = X ^ 2) (hnc : ¬ 2 ∣ c) :
    ∃ u w k : ℕ, 0 < u ∧ 0 < w ∧ u % 2 = 1 ∧ w % 2 = 1 ∧
      u.gcd w = 1 ∧ Full 4 u ∧ Full 4 w ∧ 2 ≤ k ∧
      X = u + 2 ^ k * w ∧ (Y + u = 2 ^ k * w ∨ Y + 2 ^ k * w = u) ∧
      0 < Y ∧ Y < X := by
  have hY0 : 0 < Y := Nat.pos_of_ne_zero fun h => by rw [h, zero_pow (by decide)] at hbY; omega
  have hYX : Y < X := by nlinarith
  have hco : c % 2 = 1 := by omega
  have hbo : b % 2 = 1 := by omega
  have hXo : X % 2 = 1 := odd_sq_odd (hcX ▸ hco)
  have hYo : Y % 2 = 1 := odd_sq_odd (hbY ▸ hbo)
  set p := (X - Y) / 2
  set q := (X + Y) / 2
  have hp_eq : 2 * p = X - Y := by omega
  have hq_eq : 2 * q = X + Y := by omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have ha_mul : a = 4 * p * q := by
    have hdiff : (X - Y) * (X + Y) = a := by
      zify [hYX.le] at he hbY hcX ⊢
      nlinarith
    rw [← hp_eq, ← hq_eq] at hdiff
    linarith
  have hpq : p.Coprime q := by
    refine Nat.coprime_of_dvd fun r hr hrp hrq => ?_
    have hrX : r ∣ X := by
      have : r ∣ p + q := Nat.dvd_add hrp hrq
      rwa [show p + q = X by omega] at this
    have hrY : r ∣ Y := by
      have : r ∣ q - p := Nat.dvd_sub hrq hrp
      rwa [show q - p = Y by omega] at this
    have hrb : r ∣ b := hbY ▸ dvd_pow hrY (by decide : 2 ≠ 0)
    have hrc : r ∣ c := hcX ▸ dvd_pow hrX (by decide : 2 ≠ 0)
    have hra : r ∣ a := (Nat.dvd_add_left hrb).mp (he.symm ▸ hrc)
    exact hr.not_dvd_one (hab ▸ Nat.dvd_gcd hra hrb)
  have h16a : 16 ∣ a := by
    have h4 := fa 2 Nat.prime_two h2a
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mpr h4
  have h4pq : 4 ∣ p * q := by
    rw [ha_mul, mul_assoc] at h16a
    obtain ⟨t, ht⟩ := h16a
    exact ⟨t, by omega⟩
  have hpar : (4 ∣ p ∧ q % 2 = 1) ∨ (4 ∣ q ∧ p % 2 = 1) := by
    by_cases h2p : 2 ∣ p
    · have h2nq : ¬ 2 ∣ q := fun h => Nat.prime_two.not_dvd_one (hpq ▸ Nat.dvd_gcd h2p h)
      have h4nq : (4 : ℕ).Coprime q :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2nq).pow_left 2
      exact Or.inl ⟨h4nq.dvd_of_dvd_mul_right h4pq, by omega⟩
    · have h4np : (4 : ℕ).Coprime p :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2p).pow_left 2
      exact Or.inr ⟨h4np.dvd_of_dvd_mul_left h4pq, by omega⟩
  rcases hpar with ⟨h4p, hqo⟩ | ⟨h4q, hpo⟩
  · obtain ⟨k, w, hk2, hw0, hwo, hqw, hfq, hfw, hpeq⟩ :=
      split_even_odd_factor hp0 hq0 hpq ha_mul fa h4p hqo
    refine ⟨q, w, k, hq0, hw0, hqo, hwo, hqw, hfq, hfw, hk2, by omega, Or.inr (by omega), hY0, hYX⟩
  · obtain ⟨k, w, hk2, hw0, hwo, hpw, hfp, hfw, hqeq⟩ :=
      split_even_odd_factor hq0 hp0 hpq.symm (by linarith) fa h4q hpo
    refine ⟨p, w, k, hp0, hw0, hpo, hwo, hpw, hfp, hfw, hk2, by omega, Or.inl (by omega), hY0, hYX⟩

/-! ### Case 2: `Z^2 + b = X^2` with `2 ∣ Z^2` and `¬ 2 ∣ c` -/

theorem case2_sq_asq_factor {a b c X Z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (h2a : 2 ∣ a) (haZ : a = Z ^ 2) (hcX : c = X ^ 2)
    (hnc : ¬ 2 ∣ c) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ p % 8 = q % 8 ∧
      p.gcd q = 1 ∧ Full 4 p ∧ Full 4 q ∧ p + q = 2 * X ∧ p * q = b := by
  have hZ0 : 0 < Z := Nat.pos_of_ne_zero fun h => by rw [h, zero_pow (by decide)] at haZ; omega
  have hZX : Z < X := by nlinarith
  have hbo : b % 2 = 1 := by omega
  have h16a : 2 ^ 4 ∣ Z ^ 2 := by
    rw [← haZ]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mpr (fa 2 Nat.prime_two h2a)
  have h4Z : 4 ∣ Z := by
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : Z ^ 2 ≠ 0)).mp h16a
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hv
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hZ0.ne').mpr (by omega : 2 ≤ Z.factorization 2)
  set p := X - Z
  set q := X + Z
  have hmul : p * q = b := by
    change (X - Z) * (X + Z) = b
    zify [hZX.le] at he haZ hcX ⊢
    nlinarith
  have hpo : p % 2 = 1 := by
    by_contra h
    have : p * q % 2 = 0 := by rw [Nat.mul_mod, show p % 2 = 0 by omega]; simp
    omega
  have hqo : q % 2 = 1 := by omega
  have hpq : p.Coprime q := by
    refine Nat.coprime_of_dvd fun r hr hrp hrq => ?_
    have hrb : r ∣ b := hmul ▸ dvd_mul_of_dvd_left hrp q
    have hr2 : r ≠ 2 := by rintro rfl; omega
    have hr2Z : r ∣ 2 * Z := by
      have : r ∣ q - p := Nat.dvd_sub hrq hrp
      rwa [show q - p = 2 * Z by omega] at this
    have hrZ : r ∣ Z := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left hr2Z
    have hra : r ∣ a := haZ ▸ dvd_pow hrZ (by decide : 2 ≠ 0)
    exact hr.not_dvd_one (hab ▸ Nat.dvd_gcd hra hrb)
  have hfp : Full 4 p := full_four_of_dvd_coprime hpq (hmul.symm ▸ fb)
  have hfq : Full 4 q := full_four_of_dvd_coprime hpq.symm (by rw [mul_comm, hmul]; exact fb)
  exact ⟨p, q, by omega, by omega, hpo, hqo, by omega, hpq, hfp, hfq, by omega, hmul⟩

/-! ### Quadratic-residue subgroup restrictions & divisor-witness corollaries -/

private theorem mod8_17_of_sq_sub_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {X Z : ℕ}
    (hndZ : ¬ p ∣ Z) (hdvd : (p : ℤ) ∣ (X : ℤ) ^ 2 - 2 * (Z : ℤ) ^ 2) :
    p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((X : ZMod p) ^ 2 - 2 * (Z : ZMod p) ^ 2) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((X : ℤ) ^ 2 - 2 * (Z : ℤ) ^ 2) p).mpr hdvd
    push_cast at this; exact this
  have hZ0 : (Z : ZMod p) ≠ 0 := by
    intro h; exact hndZ ((ZMod.natCast_eq_zero_iff Z p).mp h)
  have hsq : IsSquare (2 : ZMod p) := by
    refine ⟨(X : ZMod p) / (Z : ZMod p), ?_⟩
    field_simp [hZ0]
    linear_combination -h0
  exact (ZMod.exists_sq_eq_two_iff hp2).mp (by rcases hsq with ⟨r, hr⟩; exact ⟨r, by simpa [sq] using hr⟩)

private theorem mod4_1_of_sq_add_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {Y Z : ℕ}
    (hndZ : ¬ p ∣ Z) (hdvd : p ∣ Y ^ 2 + Z ^ 2) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : (Y : ZMod p) ^ 2 + (Z : ZMod p) ^ 2 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (Y ^ 2 + Z ^ 2) p).mpr hdvd
    push_cast at this; exact this
  have hZ0 : (Z : ZMod p) ≠ 0 := fun h => hndZ ((ZMod.natCast_eq_zero_iff Z p).mp h)
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp
    ⟨(Y : ZMod p) / (Z : ZMod p), by field_simp [hZ0]; linear_combination -h0⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

private theorem mod8_13_of_sq_add_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {Y Z : ℕ}
    (hndZ : ¬ p ∣ Z) (hdvd : p ∣ Y ^ 2 + 2 * Z ^ 2) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : (Y : ZMod p) ^ 2 + 2 * (Z : ZMod p) ^ 2 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (Y ^ 2 + 2 * Z ^ 2) p).mpr hdvd
    push_cast at this; exact this
  have hZ0 : (Z : ZMod p) ≠ 0 := fun h => hndZ ((ZMod.natCast_eq_zero_iff Z p).mp h)
  have hsq : ∃ r : ZMod p, (-2 : ℤ) = r ^ 2 := by
    refine ⟨(Y : ZMod p) / (Z : ZMod p), ?_⟩
    push_cast; field_simp [hZ0]; linear_combination -h0
  have hleg : legendreSym p (-2 : ℤ) = 1 := by
    rcases hsq with ⟨r, hr⟩
    rw [legendreSym.eq_one_iff]
    · exact ⟨r, by rw [hr, sq]⟩
    · intro h
      have : (2 : ZMod p) = 0 := by push_cast at h; linear_combination -h
      exact hp2 (by
        have := (ZMod.natCast_eq_zero_iff 2 p).mp this
        have := Nat.le_of_dvd (by decide) this
        have := hp.two_le; omega)
  rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by ring, legendreSym.mul,
    legendreSym.at_neg_one hp2, legendreSym.at_two hp2] at hleg
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hc4 := ZMod.χ₄_nat_mod_four p
  have hc8 := ZMod.χ₈_nat_mod_eight p
  have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [show p % 4 = 1 by omega] at hc4
    rw [h] at hc8
    rw [hc4, hc8] at hleg
    simp [ZMod.χ₄, ZMod.χ₈] at hleg
  · rw [show p % 4 = 3 by omega] at hc4
    rw [h] at hc8
    rw [hc4, hc8] at hleg
    simp [ZMod.χ₄, ZMod.χ₈] at hleg

private theorem subgroup_closure {P : ℕ → Prop} (h1 : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b)) {n : ℕ} (hn : 0 < n)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ n → P p) {d : ℕ} (hd : d ∣ n) : P d := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hde1 : d = 1
    · exact hde1 ▸ h1
    · set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hde1
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hq0 : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd0 hpd) hp.pos
      have hqlt : d / p < d := Nat.div_lt_self hd0 hp.one_lt
      have hqd : d / p ∣ d := Nat.div_dvd_of_dvd hpd
      rw [← Nat.mul_div_cancel' hpd]
      exact hmul p (d / p) (hpr p hp (hpd.trans hd)) (ih (d / p) hqlt (hqd.trans hd) hq0)

/-- If `2 * Z^2 + b = X^2` (`b > 0` odd, `a = 2 * Z^2` coprime to `b`), every divisor `d ∣ b`
satisfies `d % 8 = 1 ∨ d % 8 = 7`. -/
theorem dvd_mod8_17_of_two_sq_add {b X Z : ℕ} (hb : 0 < b) (hbo : b % 2 = 1)
    (hcop : (2 * Z ^ 2).Coprime b) (he : 2 * Z ^ 2 + b = X ^ 2)
    {d : ℕ} (hd : d ∣ b) : d % 8 = 1 ∨ d % 8 = 7 := by
  refine subgroup_closure (P := fun m => m % 8 = 1 ∨ m % 8 = 7) (Or.inl rfl)
    (fun u v hu hv => by rw [Nat.mul_mod, Nat.mul_mod]; rcases hu with h | h <;> rcases hv with g | g <;> simp [h, g])
    hb (fun p hp hpb => ?_) hd
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hndZ : ¬ p ∣ Z := fun h =>
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) 2) hpb)
  have hzd : (p : ℤ) ∣ (X : ℤ) ^ 2 - 2 * (Z : ℤ) ^ 2 := by
    have : (X : ℤ) ^ 2 - 2 * (Z : ℤ) ^ 2 = (b : ℤ) := by zify at he; linarith
    rw [this]; exact_mod_cast hpb
  exact mod8_17_of_sq_sub_two hp hp2 hndZ hzd

/-- If `Z^2 + Y^2 = c` (`c > 0` odd, `Z^2` coprime to `Y^2`), every divisor `d ∣ c`
satisfies `d % 4 = 1`. -/
theorem dvd_mod4_1_of_sq_add {c Y Z : ℕ} (hc : 0 < c) (hco : c % 2 = 1)
    (hcop : (Z ^ 2).Coprime (Y ^ 2)) (he : Z ^ 2 + Y ^ 2 = c)
    {d : ℕ} (hd : d ∣ c) : d % 4 = 1 := by
  refine subgroup_closure (P := fun m => m % 4 = 1) rfl
    (fun u v hu hv => by rw [Nat.mul_mod, hu, hv])
    hc (fun p hp hpc => ?_) hd
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hndZ : ¬ p ∣ Z := fun h => by
    have hz : p ∣ Z ^ 2 := dvd_pow h (by decide : 2 ≠ 0)
    have hy : p ∣ Y ^ 2 := (Nat.dvd_add_right hz).mp (he.symm ▸ hpc)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hz hy)
  exact mod4_1_of_sq_add_sq hp hp2 hndZ (by rw [add_comm]; exact he ▸ hpc)

/-- If `2 * Z^2 + Y^2 = c` (`c > 0` odd, `2 * Z^2` coprime to `Y^2`), every divisor `d ∣ c`
satisfies `d % 8 = 1 ∨ d % 8 = 3`. -/
theorem dvd_mod8_13_of_two_sq_add {c Y Z : ℕ} (hc : 0 < c) (hco : c % 2 = 1)
    (hcop : (2 * Z ^ 2).Coprime (Y ^ 2)) (he : 2 * Z ^ 2 + Y ^ 2 = c)
    {d : ℕ} (hd : d ∣ c) : d % 8 = 1 ∨ d % 8 = 3 := by
  refine subgroup_closure (P := fun m => m % 8 = 1 ∨ m % 8 = 3) (Or.inl rfl)
    (fun u v hu hv => by rw [Nat.mul_mod, Nat.mul_mod]; rcases hu with h | h <;> rcases hv with g | g <;> simp [h, g])
    hc (fun p hp hpc => ?_) hd
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hndZ : ¬ p ∣ Z := fun h => by
    have hz : p ∣ 2 * Z ^ 2 := dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) 2
    have hy : p ∣ Y ^ 2 := (Nat.dvd_add_right hz).mp (he.symm ▸ hpc)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hz hy)
  exact mod8_13_of_sq_add_two hp hp2 hndZ (by rw [add_comm]; exact he ▸ hpc)

end JSP000780.R31
