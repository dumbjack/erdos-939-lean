module
public import Erdos939.Mask50
public import Erdos939.Mixed445
public import Erdos939.FiveFullClosure
public import Erdos939.SharpFiberFourBounds
public import Erdos939.FinalAssembly

@[expose] public section

/-!
# `Mask50Closure` — Unconditional `c < 2 ^ 50` and Mixed `(4, 4, 5)` / `(4, 4, 6)` Closure

Combines:
- `Mask50`: pure-kernel exclusion of all coprime `4`-full sums `a + b = c` with `c < 2 ^ 50`.
- `Mixed445`: pure-kernel exclusion of coprime `4`-full `+` `4`-full `=` odd `5`-full in `[2 ^ 50, 2 ^ 51)`.
- `r24_five_full_closure` (`FiveFullClosure`): `Full 5 n → ProductRep5 n`.
- `r27_sharp_fiber4` (`SharpFiberFourBounds`, read-only): sharp `Fiber.four` stratified bounds
  (`even_c_lt_pow50_of_pow7_dvd`, `full5_c_odd_and_lt_pow51`, `full6_c_odd_and_lt_pow44`,
  `even_c_only_4_5_6_of_window50`, `all_four_targets_of_shrunk_window`).
-/

namespace JSP000780.Mask50Closure

open JSP000780.Targets JSP000780.Assembly JSP000780.UnconditionalBounds
open JSP000780.FiveFullClosure JSP000780.SharpFiberFour

private lemma full_four_of_full_five {n : ℕ} (h : Full 5 n) : Full 4 n :=
  fun p hp hd => (h p hp hd).trans' (by decide)

private lemma full_five_of_full_six {n : ℕ} (h : Full 6 n) : Full 5 n :=
  fun p hp hd => (h p hp hd).trans' (by decide)

/-- Pure kernel-checked exclusion of all coprime `4`-full sums `a + b = c` with `c < 2 ^ 50`. -/
theorem no_four_full_sum_below_50 {a b c : ℕ}
    (ha : Full 4 a) (hb : Full 4 b) (hc : Full 4 c)
    (hab : a.Coprime b) (hlt : c < 2 ^ 50) : a + b ≠ c :=
  JSP000780.Finite.mask_bounded_product_no_coprime_sum50 a b c
    (target_full_four_productRep ha)
    (target_full_four_productRep hb)
    (target_full_four_productRep hc)
    hlt hab

/-- Every coprime `4`-full sum satisfies `2 ^ 50 ≤ c`. -/
theorem four_full_c_ge_pow50 {a b c : ℕ}
    (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) :
    2 ^ 50 ≤ c := by
  by_contra h
  exact no_four_full_sum_below_50 fa fb fc hab (by omega) he

/-- Every coprime `4`-full sum with `0 < a, b` lies in `[2 ^ 50, 2 ^ 74)`. -/
theorem four_full_c_in_window50_74 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) :
    2 ^ 50 ≤ c ∧ c < 2 ^ 74 :=
  ⟨four_full_c_ge_pow50 he hab fa fb fc,
   (four_full_c_in_window74 ha hb he hab fa fb fc).2⟩

/-- Unconditional elimination of `2 ^ 7 ∣ c` for all coprime `4`-full sums `a + b = c`. -/
theorem not_two_pow_seven_dvd_c {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) :
    ¬ (2 ^ 7 ∣ c) := by
  intro hd7
  have hlt := even_c_lt_pow50_of_pow7_dvd ha hb he hab fa fb fc hd7
  exact no_four_full_sum_below_50 fa fb fc hab hlt he

/-- Every even-`c` coprime `4`-full sum satisfies `2 ^ 50 ≤ c` and lies in one of the
three exact dyadic-valuation bands `v_2(c) = 4 (< 2^62)`, `5 (< 2^57)`, or `6 (< 2^53)`. -/
theorem even_c_val2_4_5_6_bands {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : a + b = c) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc : Full 4 c) (h2c : 2 ∣ c) :
    2 ^ 50 ≤ c ∧
      ((c.factorization 2 = 4 ∧ c < 2 ^ 62) ∨
       (c.factorization 2 = 5 ∧ c < 2 ^ 57) ∨
       (c.factorization 2 = 6 ∧ c < 2 ^ 53)) := by
  refine ⟨four_full_c_ge_pow50 he hab fa fb fc, ?_⟩
  have ⟨hm4, _⟩ := even_c_val2_range ha hb he hab fa fb fc h2c
  have hlt := even_c_stratified_lt ha hb he hab fa fb fc h2c
  have hm_lt7 : c.factorization 2 < 7 := by
    by_contra hge
    have hd7 : 2 ^ 7 ∣ c :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    exact not_two_pow_seven_dvd_c ha hb he hab fa fb fc hd7
  have hcases : c.factorization 2 = 4 ∨ c.factorization 2 = 5 ∨ c.factorization 2 = 6 := by omega
  rcases hcases with e | e | e
  · rw [e] at hlt; exact Or.inl ⟨e, hlt⟩
  · rw [e] at hlt; exact Or.inr (Or.inl ⟨e, hlt⟩)
  · rw [e] at hlt; exact Or.inr (Or.inr ⟨e, hlt⟩)

/-- **Complete unconditional exclusion of all coprime mixed `(4, 4, 6)` sums `a + b = c`.** -/
theorem no_coprime_446 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc6 : Full 6 c) :
    a + b ≠ c := by
  intro he
  have hlt44 := (full6_c_odd_and_lt_pow44 ha hb he hab fa fb fc6).2
  have fc4 := full_four_of_full_five (full_five_of_full_six fc6)
  exact no_four_full_sum_below_50 fa fb fc4 hab (by omega) he

/-- **Complete unconditional exclusion of all coprime mixed `(4, 4, 5)` sums `a + b = c`.** -/
theorem no_coprime_445 {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (fa : Full 4 a) (fb : Full 4 b) (fc5 : Full 5 c) :
    a + b ≠ c := by
  intro he
  have ⟨hodd2, hlt51⟩ := full5_c_odd_and_lt_pow51 ha hb he hab fa fb fc5
  have fc4 := full_four_of_full_five fc5
  rcases Nat.lt_or_ge c (2 ^ 50) with hlt50 | hge50
  · exact no_four_full_sum_below_50 fa fb fc4 hab hlt50 he
  · have hmod : c % 2 = 1 := by
      have : c % 2 ≠ 0 := fun h0 => hodd2 (Nat.dvd_of_mod_eq_zero h0)
      omega
    exact JSP000780.Finite.mask_mixed445_no_coprime_sum_hi a b c
      (target_full_four_productRep fa)
      (target_full_four_productRep fb)
      (target_full_five_productRep5 (by omega) fc5)
      hge50 hlt51 hmod hab he

/-- Remaining even-`c` region after `Mask50` + `r27`: only `v_2(c) ∈ {4, 5, 6}` above `2 ^ 50`. -/
theorem even_c_only_4_5_6
    (h4 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b → Full 4 a → Full 4 b → Full 4 c →
      c.factorization 2 = 4 → 2 ^ 50 ≤ c → c < 2 ^ 62 → False)
    (h5 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b → Full 4 a → Full 4 b → Full 4 c →
      c.factorization 2 = 5 → 2 ^ 50 ≤ c → c < 2 ^ 57 → False)
    (h6 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b → Full 4 a → Full 4 b → Full 4 c →
      c.factorization 2 = 6 → 2 ^ 50 ≤ c → c < 2 ^ 53 → False) :
    EvenCRemaining :=
  even_c_only_4_5_6_of_window50 (fun _ _ _ => no_four_full_sum_below_50) h4 h5 h6

/-- Remaining odd-`c` region after `Mask50` + `Mixed445` + `r27` (`2 ^ 50 ≤ c < 2 ^ 74`,
`¬ Full 5 c`, and all sharp `Fiber.four` ratio and `2`-adic bounds). -/
def OddC50Remaining : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
    Full 4 a → Full 4 b → Full 4 c → ¬ Full 5 c →
    2 ∣ a → ¬ 2 ∣ c →
    2 ^ 50 ≤ c → c < 2 ^ 74 →
    (7 * b ≤ 3 * a → c < 2 ^ 71) →
    (4 * b ≤ a → c < 2 ^ 67) →
    (9 * b ≤ a → c < 2 ^ 62) →
    (99 * b ≤ a → c < 2 ^ 55) →
    (b ≤ a → ¬ 2 ^ 29 ∣ a) →
    (4 * b ≤ a → ¬ 2 ^ 16 ∣ a) →
    (9 * b ≤ a → ¬ 2 ^ 12 ∣ a) →
    (9 * a ≤ b → c < 2 ^ 71) →
    (99 * a ≤ b → c < 2 ^ 66) → False

/-- **Unconditional reduction of all four original JSP-000780 root targets** to the
three even-`c` dyadic bands (`v_2(c) = 4, 5, 6` above `2 ^ 50`) and `OddC50Remaining`
(`2 ^ 50 ≤ c < 2 ^ 74`, `¬ Full 5 c`). -/
theorem all_four_targets_of_window50_shrunk
    (h4 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b → Full 4 a → Full 4 b → Full 4 c →
      c.factorization 2 = 4 → 2 ^ 50 ≤ c → c < 2 ^ 62 → False)
    (h5 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b → Full 4 a → Full 4 b → Full 4 c →
      c.factorization 2 = 5 → 2 ^ 50 ≤ c → c < 2 ^ 57 → False)
    (h6 : ∀ a b c : ℕ, 0 < a → a < b → a + b = c → a.Coprime b → Full 4 a → Full 4 b → Full 4 c →
      c.factorization 2 = 6 → 2 ^ 50 ≤ c → c < 2 ^ 53 → False)
    (hodd : OddC50Remaining) :
    Target_JSP000780_FourFull ∧ Target_JSP000780_HigherPowerful ∧
    Erdos939.Erdos939Sums 4 = ∅ ∧ ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty) := by
  refine all_four_targets_of_shrunk_window (even_c_only_4_5_6 h4 h5 h6) ?_
  intro a b c ha hb he hab fa fb fc h2a h2c _ hc74 r1 r2 r3 r4 r5 r6 r7 r8 r9
  have hc50 := four_full_c_ge_pow50 he hab fa fb fc
  have hn5 : ¬ Full 5 c := fun fc5 => no_coprime_445 ha hb hab fa fb fc5 he
  exact hodd a b c ha hb he hab fa fb fc hn5 h2a h2c hc50 hc74 r1 r2 r3 r4 r5 r6 r7 r8 r9

end JSP000780.Mask50Closure
