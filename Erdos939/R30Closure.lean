module
public import Erdos939.Mask50Closure
public import Erdos939.PosPairFiberFourBounds
public import Erdos939.PairFiberFourBounds
public import Erdos939.Ev4
public import Erdos939.Ev5
public import Erdos939.Ev6

@[expose] public section

/-!
# `R30Closure` — Unconditional Elimination of ALL Even `c` for JSP-000780 (Erdős #939)

Combines:
- `Mask50Closure` (`r28_parallel_push`, read-only): pure-kernel exclusion of `c < 2 ^ 50`,
  complete exclusion of mixed `(4, 4, 5)` and `(4, 4, 6)`, and `¬ (2 ^ 7 ∣ c)`.
- `PosPairFiberFourBounds` (`r30_parallel_push`): positive-weight pair-overlap upgrade at
  `qPair = 11 / 4`, cutting `v_2(c) = 4` unconditionally below `2 ^ 58` (and all even `c < 2 ^ 58`).
- `PairFiberFourBounds` (`r29_p2_overlap`, read-only): zero-weight pair-overlap upgrade at
  `qPair = 11 / 4`, cutting odd `c` unconditionally below `2 ^ 65`.
- `Ev6` (`v_2(c) = 6`, `[2^50, 2^53)`), `Ev5` (`v_2(c) = 5`, `[2^50, 2^57)`),
  `Ev4` (`v_2(c) = 4`, `[2^50, 2^58)`): pure-kernel dyadic-valuation sieve certificates.

## Main unconditional results
1. `not_two_pow_six_dvd_c`: no coprime `4`-full sum `a + b = c` has `2 ^ 6 ∣ c`.
2. `not_two_pow_five_dvd_c`: no coprime `4`-full sum `a + b = c` has `2 ^ 5 ∣ c`.
3. `not_two_dvd_c`: **no coprime `4`-full sum `a + b = c` has `2 ∣ c` (all even `c` eliminated).**
4. `all_four_targets_of_odd50_65`: reduces all four original JSP-000780 root targets strictly
   to odd `c ∈ [2 ^ 50, 2 ^ 65)` with `2 ∣ a`, `¬ Full 5 c`, and `r27`'s sharp side filters.
5. `all_four_targets_of_frame_two_and_odd50_55`: conditional on `HasSquareFrameTwo`, reduces
   all four original root targets strictly to odd `c ∈ [2 ^ 50, 2 ^ 55)`.
-/

set_option autoImplicit false

namespace JSP000780.R30Closure

open JSP000780.Targets JSP000780.Assembly JSP000780.UnconditionalBounds
open JSP000780.SharpFiberFour JSP000780.Mask50Closure
open JSP000780.PairOverlap JSP000780.PosPairOverlap

private lemma full_four_div_two_pow {c k : ℕ} (hc : 0 < c) (fc : Full 4 c)
    (hval : c.factorization 2 = k) : Full 4 (c / 2 ^ k) := by
  have hdvd : 2 ^ k ∣ c :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hc.ne').mpr hval.ge
  intro p hp hpm
  by_cases hp2 : p = 2
  · subst hp2
    have hd1 : 2 ^ (k + 1) ∣ c := by
      obtain ⟨t, ht⟩ := hpm
      refine ⟨t, ?_⟩
      have hmul : 2 ^ k * (c / 2 ^ k) = c := Nat.mul_div_cancel' hdvd
      rw [ht] at hmul
      calc c = 2 ^ k * (2 * t) := hmul.symm
        _ = 2 ^ (k + 1) * t := by ring
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hc.ne').mp hd1
    omega
  · have hcop : Nat.Coprime (2 ^ k) p := (Nat.coprime_primes Nat.prime_two hp).mpr
      (Ne.symm hp2) |>.pow_left k
    have hpc : p ∣ c := hpm.trans (Nat.div_dvd_of_dvd hdvd)
    have hfac : c.factorization p = (2 ^ k).factorization p + (c / 2 ^ k).factorization p := by
      have hmul : 2 ^ k * (c / 2 ^ k) = c := Nat.mul_div_cancel' hdvd
      conv_lhs => rw [← hmul]
      have hm0 : c / 2 ^ k ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul; omega
      exact Nat.factorization_mul_apply_of_coprime
        (Nat.Coprime.pow_left k (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by
          obtain ⟨t, ht⟩ := h2
          have hd1 : 2 ^ (k + 1) ∣ c := ⟨t, by
            rw [ht] at hmul
            calc c = 2 ^ k * (2 * t) := hmul.symm
              _ = 2 ^ (k + 1) * t := by ring⟩
          have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hc.ne').mp hd1
          omega))
    have hzero : (2 ^ k).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h dvd_rfl)
    have hfc := fc p hp hpc
    omega

private lemma no_sum_val2_eq_6 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hv : c.factorization 2 = 6) : False := by
  have hlo := four_full_c_ge_pow50 he hab fa fb fc
  have h2 : 2 ∣ c := Nat.dvd_of_factorization_pos (by omega)
  have hhi : c < 2 ^ 53 := by
    have hs := even_c_stratified_lt ha hb he hab fa fb fc h2
    rwa [hv] at hs
  have hdiv : c % 64 = 0 := Nat.mod_eq_zero_of_dvd
    (show 64 ∣ c from (Nat.prime_two.pow_dvd_iff_le_factorization (k := 6) (by omega)).mpr hv.ge)
  have hndiv : c % 128 ≠ 0 := fun h0 => by
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 7) (by omega)).mp
      (show 2 ^ 7 ∣ c from Nat.dvd_of_mod_eq_zero h0)
    omega
  exact JSP000780.Finite.ev6_no_coprime_sum a b c
    (target_full_four_productRep fa) (target_full_four_productRep fb)
    (target_full_four_productRep (full_four_div_two_pow (by omega) fc hv))
    hlo hhi hdiv hndiv hab he

private lemma no_sum_val2_eq_5 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hv : c.factorization 2 = 5) : False := by
  have hlo := four_full_c_ge_pow50 he hab fa fb fc
  have h2 : 2 ∣ c := Nat.dvd_of_factorization_pos (by omega)
  have hhi : c < 2 ^ 57 := by
    have hs := even_c_stratified_lt ha hb he hab fa fb fc h2
    rwa [hv] at hs
  have hdiv : c % 32 = 0 := Nat.mod_eq_zero_of_dvd
    (show 32 ∣ c from (Nat.prime_two.pow_dvd_iff_le_factorization (k := 5) (by omega)).mpr hv.ge)
  have hndiv : c % 64 ≠ 0 := fun h0 => by
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 6) (by omega)).mp
      (show 2 ^ 6 ∣ c from Nat.dvd_of_mod_eq_zero h0)
    omega
  exact JSP000780.Finite.ev5_no_coprime_sum a b c
    (target_full_four_productRep fa) (target_full_four_productRep fb)
    (target_full_four_productRep (full_four_div_two_pow (by omega) fc hv))
    hlo hhi hdiv hndiv hab he

private lemma no_sum_val2_eq_4 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (hv : c.factorization 2 = 4) : False := by
  have hlo := four_full_c_ge_pow50 he hab fa fb fc
  have hhi := even_c_v4_lt_pow58 ha hb he hab fa fb fc hv
  have hdiv : c % 16 = 0 := Nat.mod_eq_zero_of_dvd
    (show 16 ∣ c from (Nat.prime_two.pow_dvd_iff_le_factorization (k := 4) (by omega)).mpr hv.ge)
  have hndiv : c % 32 ≠ 0 := fun h0 => by
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 5) (by omega)).mp
      (show 2 ^ 5 ∣ c from Nat.dvd_of_mod_eq_zero h0)
    omega
  exact JSP000780.Finite.ev4_no_coprime_sum a b c
    (target_full_four_productRep fa) (target_full_four_productRep fb)
    (target_full_four_productRep (full_four_div_two_pow (by omega) fc hv))
    hlo hhi hdiv hndiv hab he

/-- Unconditional elimination of `2 ^ 6 ∣ c` for all coprime `4`-full sums `a + b = c`. -/
theorem not_two_pow_six_dvd_c {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) : ¬ (2 ^ 6 ∣ c) := by
  intro hd6
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd6
  rcases eq_or_lt_of_le hle with hv | hgt
  · exact no_sum_val2_eq_6 ha hb he hab fa fb fc hv.symm
  · exact not_two_pow_seven_dvd_c ha hb he hab fa fb fc
      ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hgt)

/-- Unconditional elimination of `2 ^ 5 ∣ c` for all coprime `4`-full sums `a + b = c`. -/
theorem not_two_pow_five_dvd_c {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) : ¬ (2 ^ 5 ∣ c) := by
  intro hd5
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd5
  rcases eq_or_lt_of_le hle with hv | hgt
  · exact no_sum_val2_eq_5 ha hb he hab fa fb fc hv.symm
  · exact not_two_pow_six_dvd_c ha hb he hab fa fb fc
      ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hgt)

/-- **Unconditional elimination of ALL even `c`:** no coprime `4`-full sum `a + b = c`
with `0 < a, b` has `2 ∣ c`. -/
theorem not_two_dvd_c {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) : ¬ (2 ∣ c) := by
  intro hd2
  have hle : 4 ≤ c.factorization 2 := fc 2 Nat.prime_two hd2
  rcases eq_or_lt_of_le hle with hv | hgt
  · exact no_sum_val2_eq_4 ha hb he hab fa fb fc hv.symm
  · exact not_two_pow_five_dvd_c ha hb he hab fa fb fc
      ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hgt)

/-- Remaining region after `r30`: strictly odd `c ∈ [2 ^ 50, 2 ^ 65)` with `2 ∣ a`,
`¬ Full 5 c`, and the active `r27` sharp `Fiber.four` ratio and `2`-adic side filters. -/
def OddC50To65Remaining : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
    Full 4 a → Full 4 b → Full 4 c → ¬ Full 5 c →
    2 ∣ a → ¬ 2 ∣ c →
    2 ^ 50 ≤ c → c < 2 ^ 65 →
    (9 * b ≤ a → c < 2 ^ 62) →
    (99 * b ≤ a → c < 2 ^ 55) →
    (b ≤ a → ¬ 2 ^ 29 ∣ a) →
    (4 * b ≤ a → ¬ 2 ^ 16 ∣ a) →
    (9 * b ≤ a → ¬ 2 ^ 12 ∣ a) → False

/-- **Unconditional reduction of all four original JSP-000780 root targets** strictly to
odd `c ∈ [2 ^ 50, 2 ^ 65)` with `2 ∣ a`, `¬ Full 5 c`, and sharp side filters (zero even `c` remain). -/
theorem all_four_targets_of_odd50_65 (hodd : OddC50To65Remaining) :
    Target_JSP000780_FourFull ∧ Target_JSP000780_HigherPowerful ∧
    Erdos939.Erdos939Sums 4 = ∅ ∧ ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty) := by
  refine all_four_targets_of_window50_shrunk ?_ ?_ ?_ ?_
  · intro a b c ha hlt he hab fa fb fc hv _ _
    exact no_sum_val2_eq_4 ha (by omega) he hab fa fb fc hv
  · intro a b c ha hlt he hab fa fb fc hv _ _
    exact no_sum_val2_eq_5 ha (by omega) he hab fa fb fc hv
  · intro a b c ha hlt he hab fa fb fc hv _ _
    exact no_sum_val2_eq_6 ha (by omega) he hab fa fb fc hv
  · intro a b c ha hb he hab fa fb fc hn5 h2a h2c h50 _ _ _ r3 r4 r5 r6 r7 _ _
    have h65 := odd_c_lt_pow65 ha hb he hab fa fb fc h2c
    exact hodd a b c ha hb he hab fa fb fc hn5 h2a h2c h50 h65 r3 r4 r5 r6 r7

/-- Clean minimal-hypothesis version: excluding odd `c ∈ [2 ^ 50, 2 ^ 65)` alone settles all four
original JSP-000780 root targets unconditionally. -/
theorem all_four_targets_of_odd50_65_simple
    (hodd : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
      Full 4 a → Full 4 b → Full 4 c → ¬ 2 ∣ c → 2 ^ 50 ≤ c → c < 2 ^ 65 → False) :
    Target_JSP000780_FourFull ∧ Target_JSP000780_HigherPowerful ∧
    Erdos939.Erdos939Sums 4 = ∅ ∧ ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty) :=
  all_four_targets_of_odd50_65 fun a b c ha hb he hab fa fb fc _ _ h2c h50 h65 _ _ _ _ _ =>
    hodd a b c ha hb he hab fa fb fc h2c h50 h65

/-- **Conditional reduction under `HasSquareFrameTwo`:** with even `c` already unconditionally
eliminated and `c < 2 ^ 50` already eliminated, all four targets reduce to odd `c ∈ [2 ^ 50, 2 ^ 55)`. -/
theorem all_four_targets_of_frame_two_and_odd50_55 (hF2 : HasSquareFrameTwo)
    (hodd55 : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
      Full 4 a → Full 4 b → Full 4 c → ¬ 2 ∣ c → 2 ^ 50 ≤ c → c < 2 ^ 55 → False) :
    Target_JSP000780_FourFull ∧ Target_JSP000780_HigherPowerful ∧
    Erdos939.Erdos939Sums 4 = ∅ ∧ ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty) := by
  refine all_four_targets_of_frame_two_and_odd55 hF2 ?_ ?_
  · intro a b c ha hlt he hab fa fb fc hd2
    exact not_two_dvd_c ha (by omega) he hab fa fb fc hd2
  · intro a b c ha hb he hab fa fb fc h2c h55
    exact hodd55 a b c ha hb he hab fa fb fc h2c (four_full_c_ge_pow50 he hab fa fb fc) h55

end JSP000780.R30Closure
