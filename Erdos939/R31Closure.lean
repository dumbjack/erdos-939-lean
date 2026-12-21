module
public import Erdos939.R30Closure
public import Erdos939.OddCutoff
public import Erdos939.SquareParityHelpers
public import Erdos939.OddSieve

@[expose] public section

/-!
# `R31Closure` — Unconditional Closure of All Four JSP-000780 (Erdős #939) Targets

Combines:
- `R30Closure` (`r30_parallel_push`, read-only): unconditional elimination of all `c < 2 ^ 50`,
  all mixed `(4, 4, 5)` and `(4, 4, 6)` triples, all even `c`, and all odd `c ≥ 2 ^ 65`, reducing
  the four root targets to `OddC50To65Remaining` (odd `c ∈ [2 ^ 50, 2 ^ 65)` with `2 ∣ a`,
  `¬ Full 5 c`, and the `r27` ratio/`2`-adic side filters).
- `OddCutoff` (`r31_parallel_push`): weighted stratified bound `c < oddB = 32792506922539074408`
  and reduction of every surviving odd `c` to the 77 explicit families in `oddFamilies`.
- `SquareParityHelpers` (`r31_parallel_push`): `2`-adic decomposition of `a`, Case 1/Case 2
  factorizations (`(sq, sq, *)` and `(sq, *, sq)`), quadratic-residue divisor constraints
  (`{1, 7} mod 8`, `{1} mod 4`, `{1, 3} mod 8`), and prime-exponent-1 exclusion for `5 ∥ Y`.
- `OddSieve` (`r31_parallel_push`, pure kernel over `Mask50Core`): complete 3-band, 6-bucket,
  mod-240 exclusion plus Case 1 (sole coprime hit `Y = 3404906385` with `5 ∥ Y`) and Case 2.
-/

set_option autoImplicit false

namespace JSP000780.R31Closure

open JSP000780.Targets JSP000780.Assembly JSP000780.Mask50Closure JSP000780.R30Closure
open JSP000780.R31 JSP000780.Finite

private lemma oddFamilies_eq : oddFamilies = sieveOddFamilies := rfl
private lemma sqfree271_eq : sqfree271 = sieveSqfree271 := rfl

private lemma family_val_lt_oddB {y z w u t xlo xhi x : ℕ}
    (hf : (y, z, w, u, t, xlo, xhi) ∈ sieveOddFamilies) (hxhi : x ≤ xhi) :
    x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9 < sieveOddB := by
  have hchk : sieveOddFamilies.all (fun f =>
      decide (f.2.2.2.2.2.2 ^ 4 * f.1 ^ 5 * f.2.1 ^ 6 * f.2.2.1 ^ 7 *
        f.2.2.2.1 ^ 8 * f.2.2.2.2.1 ^ 9 < sieveOddB)) = true := by decide
  have hlt := of_decide_eq_true (List.all_eq_true.mp hchk _ hf)
  dsimp only at hlt
  have hmono : x ^ 4 ≤ xhi ^ 4 := Nat.pow_le_pow_left hxhi 4
  have hmul : x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9 ≤
      xhi ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9 := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmono))))
  exact lt_of_le_of_lt hmul hlt

private lemma root_le_xmax {s : ℕ} (h : s ^ 2 < sieveOddB) : s ≤ sieveOddXMAX := by
  by_contra hgt
  have h1 : (sieveOddXMAX + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : sieveOddB ≤ (sieveOddXMAX + 1) ^ 2 := by decide
  omega

private lemma odd_of_sq_odd {s : ℕ} (h : s ^ 2 % 2 = 1) : s % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
  · exfalso
    have : s ^ 2 % 2 = 0 := by rw [pow_two, Nat.mul_mod, h0]
    omega
  · exact h1

private lemma odd_sq_mem {n s : ℕ} (hn0 : 0 < n) (hno : n % 2 = 1) (hnlt : n < sieveOddB)
    (fn : Full 4 n) (hns : n = s ^ 2) : (oSqAll (n % 240)).has n = true := by
  subst hns
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | hp
    · simp at hn0
    · exact hp
  obtain ⟨u, v, hu0, hv0, hsuv⟩ := full_four_sq_rep hs0 fn
  exact oddSqComplete hs0 (odd_of_sq_odd hno) (root_le_xmax hnlt) hu0 hv0 hsuv

private lemma odd_ns_mem {n : ℕ} (hno : n % 2 = 1) (hnlt : n < sieveOddB)
    (fn : Full 4 n) (hns : ¬ ∃ s, n = s ^ 2) : (oNsAll (n % 240)).has n = true :=
  oddNsComplete n (target_full_four_productRep fn) hno hnlt hns

private lemma ratio_band1 {a b c : ℕ} (he : a + b = c)
    (h99 : 99 * b ≤ a → c < 2 ^ 55) (hc55 : sieveOddB55 ≤ c) : sieveOddBlo1 ≤ b := by
  by_contra hlt
  have h1 : 100 * b < sieveOddB55 := by unfold sieveOddB55 sieveOddBlo1 at *; omega
  have h2 : 99 * b ≤ a := by omega
  have h3 := h99 h2
  unfold sieveOddB55 at hc55
  omega

private lemma ratio_band2 {a b c : ℕ} (he : a + b = c) (hclt : c < sieveOddB)
    (h9 : 9 * b ≤ a → c < 2 ^ 62) (hc62 : sieveOddB62 ≤ c) :
    sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2 := by
  have hnot9 : a < 9 * b := by
    by_contra hge
    have h1 := h9 (by omega)
    unfold sieveOddB62 at hc62
    omega
  unfold sieveOddB62 sieveOddBlo2 sieveOddAhi2 sieveOddB at *
  omega

/-- Complete unconditional elimination of the remaining odd-`c` region `c ∈ [2 ^ 50, 2 ^ 65)`. -/
theorem no_odd_four_full_sum_50_65 : OddC50To65Remaining := by
  intro a b c ha hb he hab fa fb fc _hfc5 h2a hnc hc50 _hc65 h9 h99 _h29 _h16 _h12
  have ha_even : a % 2 = 0 := Nat.mod_eq_zero_of_dvd h2a
  have hco : c % 2 = 1 := by
    have := mt Nat.dvd_of_mod_eq_zero hnc
    omega
  have hbo : b % 2 = 1 := by omega
  obtain ⟨y, z, w, u, t, xlo, xhi, hf, x, hxlo, hxhi, hxo, hsf, hxg, hceq⟩ :=
    odd_c_in_families ha hb he hab fa fb fc hnc hc50
  rw [oddFamilies_eq] at hf
  rw [sqfree271_eq] at hsf
  have hclt : c < sieveOddB := hceq ▸ family_val_lt_oddB hf hxhi
  have hblt : b < sieveOddB := by omega
  have hr55 := ratio_band1 he h99
  have hr62 := ratio_band2 he hclt h9
  obtain ⟨va, ao, hva4, hao0, haoo, hae, fao, ha_case⟩ := two_adic_decomp ha h2a fa
  have ha16 : a % 16 = 0 := by
    have hd : 2 ^ 4 ∣ a := by
      rw [hae]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hva4) ao
    exact Nat.mod_eq_zero_of_dvd (by simpa using hd)
  have hva64 : va ≤ 64 := by
    by_contra hgt
    have h1 : 2 ^ 65 ≤ 2 ^ va := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ va ≤ a := by rw [hae]; exact Nat.le_mul_of_pos_right _ hao0
    have h3 : sieveOddB < 2 ^ 65 := by decide
    omega
  have haolt : ao < sieveOddB := by
    have h1 : ao ≤ a := by rw [hae]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))
    omega
  have hg_ab : a.gcd b = 1 := hab
  rcases oddFamiliesComplete hf hxlo hxhi hxo hsf hxg hceq with
    ⟨rfl, rfl, rfl, hc_sq, hX_root⟩ | ⟨_hnot1, hc_ns⟩
  · -- `c` is a square: `c = X ^ 2` with `X = x ^ 2 * z ^ 3 * u ^ 4`.
    set X : ℕ := x ^ 2 * z ^ 3 * u ^ 4
    have hcX : c = X ^ 2 := by rw [hceq]; simp only [X]; ring
    have hXle : X ≤ sieveOddXMAX := root_le_xmax (hcX ▸ hclt)
    by_cases hb_sq : ∃ Y, b = Y ^ 2
    · -- Case 1: `c = X ^ 2`, `b = Y ^ 2`.
      obtain ⟨Y, hbY⟩ := hb_sq
      obtain ⟨u1, w1, k1, hu1, hw1, hu1o, hw1o, hcop1, fu1, fw1, hk1, hXeq, hYeq, hY0, _⟩ :=
        case1_sq_sq_factor ha hb he hab fa h2a hbY hcX hnc
      obtain ⟨h5, h25⟩ := oddSieve_case1 hu1 hw1 hu1o hw1o hcop1
        (target_full_four_productRep fu1) (target_full_four_productRep fw1)
        hk1 hXeq hYeq hXle hX_root
      exact not_full_four_sq_of_prime_one Nat.prime_five hY0
        (Nat.dvd_of_mod_eq_zero h5)
        (fun hd => h25 (Nat.mod_eq_zero_of_dvd (by simpa using hd)))
        (hbY ▸ fb)
    · -- `c` square, `b` non-square.
      have hb_ns := odd_ns_mem hbo hblt fb hb_sq
      rcases ha_case with
        ⟨_, _, ⟨Z, haZ⟩⟩ | ⟨hvap, ⟨ta, hta⟩, ⟨Z, haZ⟩⟩ | hao_ns
      · -- Case 2: `c = X ^ 2`, `a = Z ^ 2`.
        obtain ⟨p, q, hp0, hpq, hpo, hqo, h8, hcop2, fp, fq, hpqX, _⟩ :=
          case2_sq_asq_factor ha hb he hab fa fb h2a haZ hcX hnc
        exact oddSieve_case2 hp0 hpq hpo hqo h8 hcop2
          (target_full_four_productRep fp) (target_full_four_productRep fq)
          hpqX hXle hX_root
      · -- Bucket 0: `c` square, `b` non-square, `a = 2 * Z ^ 2` (`va` odd, `ao` square).
        have hao_sq := odd_sq_mem hao0 haoo haolt fao hta
        have hsub : ∀ d, d ∣ b → d % 8 = 1 ∨ d % 8 = 7 := fun _ hd =>
          dvd_mod8_17_of_two_sq_add (X := X) hb hbo (haZ ▸ hab) (by rw [← haZ, ← hcX]; exact he) hd
        exact oddSieve_b0 ha he hg_ab ha16 hbo hco hclt hr55 hr62
          hva4 hva64 hvap haoo hae hao_sq hb_ns hc_sq hsub
      · -- Bucket 1: `c` square, `b` non-square, `ao` non-square.
        have hao_m := odd_ns_mem haoo haolt fao hao_ns
        exact oddSieve_b1 ha he hg_ab ha16 hbo hco hclt hr55 hr62
          hva4 hva64 haoo hae hao_m hb_ns hc_sq
  · -- `c` is non-square.
    by_cases hb_sq : ∃ Y, b = Y ^ 2
    · obtain ⟨Y, hbY⟩ := hb_sq
      have hb_m := odd_sq_mem hb hbo hblt fb hbY
      rcases ha_case with
        ⟨hvap, ⟨ta, hta⟩, ⟨Z, haZ⟩⟩ | ⟨hvap, ⟨ta, hta⟩, ⟨Z, haZ⟩⟩ | hao_ns
      · -- Bucket 4: `c` non-square (`{1} mod 4`), `b` square, `a = Z ^ 2`.
        have hao_sq := odd_sq_mem hao0 haoo haolt fao hta
        have hcop_zy : (Z ^ 2).Coprime (Y ^ 2) := haZ ▸ hbY ▸ hab
        have hsub : ∀ d, d ∣ c → d % 4 = 1 := fun _ hd =>
          dvd_mod4_1_of_sq_add (by omega) hco hcop_zy (by rw [← haZ, ← hbY]; exact he) hd
        exact oddSieve_b4 ha he hg_ab ha16 hbo hco hclt hr55 hr62
          hva4 hva64 hvap haoo hae hao_sq hb_m hc_ns hsub
      · -- Bucket 5: `c` non-square (`{1, 3} mod 8`), `b` square, `a = 2 * Z ^ 2`.
        have hao_sq := odd_sq_mem hao0 haoo haolt fao hta
        have hcop_zy : (2 * Z ^ 2).Coprime (Y ^ 2) := haZ ▸ hbY ▸ hab
        have hsub : ∀ d, d ∣ c → d % 8 = 1 ∨ d % 8 = 3 := fun _ hd =>
          dvd_mod8_13_of_two_sq_add (by omega) hco hcop_zy (by rw [← haZ, ← hbY]; exact he) hd
        exact oddSieve_b5 ha he hg_ab ha16 hbo hco hclt hr55 hr62
          hva4 hva64 hvap haoo hae hao_sq hb_m hc_ns hsub
      · -- Bucket 2: `c` non-square, `b` square, `ao` non-square.
        have hao_m := odd_ns_mem haoo haolt fao hao_ns
        exact oddSieve_b2 ha he hg_ab ha16 hbo hco hclt hr55 hr62
          hva4 hva64 haoo hae hao_m hb_m hc_ns
    · -- Bucket 3: `c` non-square, `b` non-square, `a` arbitrary.
      have hb_ns := odd_ns_mem hbo hblt fb hb_sq
      have hA : IsA 3 a := by
        rcases ha_case with
          ⟨hvap, ⟨ta, hta⟩, _⟩ | ⟨hvap, ⟨ta, hta⟩, _⟩ | hao_ns
        · exact ⟨va, ao, Or.inl ⟨hva4, hva64, hvap, haoo, hae, odd_sq_mem hao0 haoo haolt fao hta⟩⟩
        · exact ⟨va, ao, Or.inr (Or.inl ⟨hva4, hva64, hvap, haoo, hae, odd_sq_mem hao0 haoo haolt fao hta⟩)⟩
        · exact ⟨va, ao, Or.inr (Or.inr ⟨hva4, hva64, haoo, hae, odd_ns_mem haoo haolt fao hao_ns⟩)⟩
      exact oddSieve_b3 ha he hg_ab ha16 hbo hco hclt hr55 hr62 hA hb_ns hc_ns

/-- Unconditional simultaneous proof of all four original JSP-000780 (Erdős #939) root targets. -/
theorem jsp000780_all_four_targets :
    Target_JSP000780_FourFull ∧ Target_JSP000780_HigherPowerful ∧
    Erdos939.Erdos939Sums 4 = ∅ ∧ ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty) :=
  all_four_targets_of_odd50_65 no_odd_four_full_sum_50_65

theorem target_four_full : Target_JSP000780_FourFull :=
  jsp000780_all_four_targets.1

theorem target_higher_powerful : Target_JSP000780_HigherPowerful :=
  jsp000780_all_four_targets.2.1

theorem erdos939_sums_four_eq_empty : Erdos939.Erdos939Sums 4 = ∅ :=
  jsp000780_all_four_targets.2.2.1

theorem not_forall_erdos939_nonempty : ¬ (∀ r ≥ 4, (Erdos939.Erdos939Sums r).Nonempty) :=
  jsp000780_all_four_targets.2.2.2

end JSP000780.R31Closure
