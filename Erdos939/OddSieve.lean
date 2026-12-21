module
public import Erdos939.FamCov
public import Erdos939.CovSq
public import Erdos939.CovNs
public import Erdos939.Case1
public import Erdos939.Case2
public import Erdos939.Buck_0_0
public import Erdos939.Buck_0_1
public import Erdos939.Buck_0_2
public import Erdos939.Buck_0_3
public import Erdos939.Buck_0_4
public import Erdos939.Buck_0_5
public import Erdos939.Buck_1_0
public import Erdos939.Buck_1_1
public import Erdos939.Buck_1_2
public import Erdos939.Buck_1_3
public import Erdos939.Buck_1_4
public import Erdos939.Buck_1_5
public import Erdos939.Buck_2_0
public import Erdos939.Buck_2_1
public import Erdos939.Buck_2_2
public import Erdos939.Buck_2_3
public import Erdos939.Buck_2_4
public import Erdos939.Buck_2_5

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem odd_coprime_two_pow {u : Nat} (hu : u % 2 = 1) : ∀ k, u.gcd (2 ^ k) = 1
  | 0 => by simp
  | k + 1 => by
    have h2 : u.gcd 2 = 1 := by
      have hg := Nat.gcd_le_right u (by decide : 0 < 2)
      have hd1 := Nat.gcd_dvd_left u 2
      have hd2 := Nat.gcd_dvd_right u 2
      have : u.gcd 2 ≠ 0 := by intro h0; rw [h0] at hd2; exact absurd (Nat.eq_zero_of_zero_dvd hd2) (by decide)
      have : u.gcd 2 ≠ 2 := by intro h2e; rw [h2e] at hd1; exact absurd (Nat.mod_eq_zero_of_dvd hd1) (by omega)
      omega
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_right (odd_coprime_two_pow hu k) h2

/-- Pure-kernel Case 1 (`c = X^2`, `b = Y^2`): returns `Y % 5 = 0 ∧ Y % 25 ≠ 0` on the
sole coprime hit (`Y = 3404906385`). -/
theorem oddSieve_case1 {u w k X Y : Nat}
    (_hu0 : 0 < u) (hw0 : 0 < w) (huo : u % 2 = 1) (hwo : w % 2 = 1)
    (hcop : u.gcd w = 1) (hpu : ProductRep u) (hpw : ProductRep w)
    (hk2 : 2 ≤ k) (hX : X = u + 2 ^ k * w)
    (hY : Y + u = 2 ^ k * w ∨ Y + 2 ^ k * w = u)
    (hXle : X ≤ sieveOddXMAX) (hR : cSqRoots.has X = true) :
    Y % 5 = 0 ∧ Y % 25 ≠ 0 := by
  have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have hu_lt : u < 5726474214 := by dsimp only [sieveOddXMAX] at hXle; omega
  have he_le : 2 ^ k * w ≤ sieveOddXMAX := by omega
  have hw_le : w ≤ 2 ^ k * w := by simpa using Nat.mul_le_mul_right w h2k_pos
  have hw_lt : w < 5726474214 := by dsimp only [sieveOddXMAX] at he_le; omega
  have hk33 : k ≤ 33 := by
    by_cases h : k ≤ 33
    · exact h
    · have h1 : 2 ^ 34 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : sieveOddXMAX < 2 ^ 34 := by decide
      have h3 : 2 ^ k ≤ 2 ^ k * w := Nat.le_mul_of_pos_right _ hw0
      omega
  have hu_m := SearchTree.has_sound _ u (fast_cover_odd_tree (B4 := 275) (B5 := 89) (B6 := 42) (B7 := 24) (by decide) (by decide) (by decide) (by decide) hUSm1Cov u hpu huo hu_lt)
  have hw_m := SearchTree.has_sound _ w (fast_cover_odd_tree (B4 := 275) (B5 := 89) (B6 := 42) (B7 := 24) (by decide) (by decide) (by decide) (by decide) hUSm1Cov w hpw hwo hw_lt)
  have he_m := coverCase1Even_sound hECase1Cov hw_m hk2 hk33 he_le
  have hu_cop_2 : u.gcd (2 ^ k) = 1 :=
    odd_coprime_two_pow huo k
  have hge : u.gcd (2 ^ k * w) = 1 := Nat.Coprime.mul_right hu_cop_2 hcop
  have hres := hCase1 u (2 ^ k * w) hu_m he_m (hX ▸ hR) hge
  have habs : absDiff u (2 ^ k * w) = Y := by
    unfold absDiff; rcases hY with h | h <;> split <;> omega
  rwa [habs] at hres

/-- Pure-kernel Case 2 (`c = X^2`, `a = Z^2`): `p + q = 2 * X` has zero coprime solutions. -/
theorem oddSieve_case2 {p q X : Nat}
    (_hp0 : 0 < p) (_hpq : p < q) (hpo : p % 2 = 1) (hqo : q % 2 = 1)
    (h8 : p % 8 = q % 8) (hcop : p.gcd q = 1) (hpp : ProductRep p) (hpq_r : ProductRep q)
    (hX : p + q = 2 * X) (hXle : X ≤ sieveOddXMAX) (hR : cSqRoots.has X = true) : False := by
  have hp_lt : p < 11452948428 := by dsimp only [sieveOddXMAX] at hXle; omega
  have hq_lt : q < 11452948428 := by dsimp only [sieveOddXMAX] at hXle; omega
  have hp_m := SearchTree.has_sound _ p (fast_cover_odd_tree (B4 := 327) (B5 := 102) (B6 := 47) (B7 := 27) (by decide) (by decide) (by decide) (by decide) hUSm2Cov p hpp hpo hp_lt)
  have hq_m := SearchTree.has_sound _ q (fast_cover_odd_tree (B4 := 327) (B5 := 102) (B6 := 47) (B7 := 27) (by decide) (by decide) (by decide) (by decide) hUSm2Cov q hpq_r hqo hq_lt)
  have hps := List.all_eq_true.mp hUSm2Split p hp_m
  have hqs := List.all_eq_true.mp hUSm2Split q hq_m
  have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod with h | h | h | h
  · have hq1 : q % 8 = 1 := by omega
    rw [h] at hps; rw [hq1] at hqs
    exact hCase2_1 p q (SearchTree.has_sound _ p hps) (SearchTree.has_sound _ q hqs) X hX hR hcop
  · have hq3 : q % 8 = 3 := by omega
    rw [h] at hps; rw [hq3] at hqs
    exact hCase2_3 p q (SearchTree.has_sound _ p hps) (SearchTree.has_sound _ q hqs) X hX hR hcop
  · have hq5 : q % 8 = 5 := by omega
    rw [h] at hps; rw [hq5] at hqs
    exact hCase2_5 p q (SearchTree.has_sound _ p hps) (SearchTree.has_sound _ q hqs) X hX hR hcop
  · have hq7 : q % 8 = 7 := by omega
    rw [h] at hps; rw [hq7] at hqs
    exact hCase2_7 p q (SearchTree.has_sound _ p hps) (SearchTree.has_sound _ q hqs) X hX hR hcop

/-- Helper for each of the 6 non-(Case 1/2) sieve buckets across all 3 bands. -/
theorem oddSieve_b0 {a b c va ao : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hva4 : 4 ≤ va) (hva64 : va ≤ 64) (hvap : va % 2 = 1) (haoo : ao % 2 = 1) (hae : a = 2 ^ va * ao)
    (hao_sq : (oSqAll (ao % 240)).has ao = true)
    (hb : (oNsAll (b % 240)).has b = true)
    (hc : (cSqBand (bandOfC c) (c % 240)).has c = true)
    (hsub : ∀ d, d ∣ b → d % 8 = 1 ∨ d % 8 = 7) : False := by
  by_cases hc55 : c < sieveOddB55
  · have hbd : bandOfC c = 0 := by unfold bandOfC; simp [hc55]
    rw [hbd] at hc
    exact hBuck_0_0 ha0 he hg ha16 hbo hco (Nat.zero_le b) (by dsimp only [sieveOddB55] at hc55; omega) ⟨⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩, by show a < sieveOddB55; omega, rfl⟩ hb hc hsub
  · by_cases hc62 : c < sieveOddB62
    · have hbd : bandOfC c = 1 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      exact hBuck_1_0 ha0 he hg ha16 hbo hco (hr55 (by omega)) (by dsimp only [sieveOddB62] at hc62; omega) ⟨⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩, by show a < sieveOddB62; omega, rfl⟩ hb hc hsub
    · have hbd : bandOfC c = 2 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      have hr := hr62 (by omega)
      exact hBuck_2_0 ha0 he hg ha16 hbo hco hr.1 (by dsimp only [sieveOddB] at hclt; omega) ⟨⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩, hr.2, rfl⟩ hb hc hsub

theorem oddSieve_b1 {a b c va ao : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hva4 : 4 ≤ va) (hva64 : va ≤ 64) (haoo : ao % 2 = 1) (hae : a = 2 ^ va * ao)
    (hao_ns : (oNsAll (ao % 240)).has ao = true)
    (hb : (oNsAll (b % 240)).has b = true)
    (hc : (cSqBand (bandOfC c) (c % 240)).has c = true) : False := by
  by_cases hc55 : c < sieveOddB55
  · have hbd : bandOfC c = 0 := by unfold bandOfC; simp [hc55]
    rw [hbd] at hc
    exact hBuck_0_1 ha0 he hg ha16 hbo hco (Nat.zero_le b) (by dsimp only [sieveOddB55] at hc55; omega) ⟨⟨va, ao, hva4, hva64, haoo, hae, hao_ns⟩, by show a < sieveOddB55; omega, rfl⟩ hb hc
  · by_cases hc62 : c < sieveOddB62
    · have hbd : bandOfC c = 1 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      exact hBuck_1_1 ha0 he hg ha16 hbo hco (hr55 (by omega)) (by dsimp only [sieveOddB62] at hc62; omega) ⟨⟨va, ao, hva4, hva64, haoo, hae, hao_ns⟩, by show a < sieveOddB62; omega, rfl⟩ hb hc
    · have hbd : bandOfC c = 2 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      have hr := hr62 (by omega)
      exact hBuck_2_1 ha0 he hg ha16 hbo hco hr.1 (by dsimp only [sieveOddB] at hclt; omega) ⟨⟨va, ao, hva4, hva64, haoo, hae, hao_ns⟩, hr.2, rfl⟩ hb hc

theorem oddSieve_b2 {a b c va ao : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hva4 : 4 ≤ va) (hva64 : va ≤ 64) (haoo : ao % 2 = 1) (hae : a = 2 ^ va * ao)
    (hao_ns : (oNsAll (ao % 240)).has ao = true)
    (hb : (oSqAll (b % 240)).has b = true)
    (hc : (cNsBand (bandOfC c) (c % 240)).has c = true) : False := by
  by_cases hc55 : c < sieveOddB55
  · have hbd : bandOfC c = 0 := by unfold bandOfC; simp [hc55]
    rw [hbd] at hc
    exact hBuck_0_2 ha0 he hg ha16 hbo hco (Nat.zero_le b) (by dsimp only [sieveOddB55] at hc55; omega) ⟨⟨va, ao, hva4, hva64, haoo, hae, hao_ns⟩, by show a < sieveOddB55; omega, rfl⟩ hb hc
  · by_cases hc62 : c < sieveOddB62
    · have hbd : bandOfC c = 1 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      exact hBuck_1_2 ha0 he hg ha16 hbo hco (hr55 (by omega)) (by dsimp only [sieveOddB62] at hc62; omega) ⟨⟨va, ao, hva4, hva64, haoo, hae, hao_ns⟩, by show a < sieveOddB62; omega, rfl⟩ hb hc
    · have hbd : bandOfC c = 2 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      have hr := hr62 (by omega)
      exact hBuck_2_2 ha0 he hg ha16 hbo hco hr.1 (by dsimp only [sieveOddB] at hclt; omega) ⟨⟨va, ao, hva4, hva64, haoo, hae, hao_ns⟩, hr.2, rfl⟩ hb hc

theorem oddSieve_b3 {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hA : IsA 3 a)
    (hb : (oNsAll (b % 240)).has b = true)
    (hc : (cNsBand (bandOfC c) (c % 240)).has c = true) : False := by
  by_cases hc55 : c < sieveOddB55
  · have hbd : bandOfC c = 0 := by unfold bandOfC; simp [hc55]
    rw [hbd] at hc
    exact hBuck_0_3 ha0 he hg ha16 hbo hco (Nat.zero_le b) (by dsimp only [sieveOddB55] at hc55; omega) ⟨hA, by show a < sieveOddB55; omega, rfl⟩ hb hc
  · by_cases hc62 : c < sieveOddB62
    · have hbd : bandOfC c = 1 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      exact hBuck_1_3 ha0 he hg ha16 hbo hco (hr55 (by omega)) (by dsimp only [sieveOddB62] at hc62; omega) ⟨hA, by show a < sieveOddB62; omega, rfl⟩ hb hc
    · have hbd : bandOfC c = 2 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      have hr := hr62 (by omega)
      exact hBuck_2_3 ha0 he hg ha16 hbo hco hr.1 (by dsimp only [sieveOddB] at hclt; omega) ⟨hA, hr.2, rfl⟩ hb hc

theorem oddSieve_b4 {a b c va ao : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hva4 : 4 ≤ va) (hva64 : va ≤ 64) (hvap : va % 2 = 0) (haoo : ao % 2 = 1) (hae : a = 2 ^ va * ao)
    (hao_sq : (oSqAll (ao % 240)).has ao = true)
    (hb : (oSqAll (b % 240)).has b = true)
    (hc : (cNsBand (bandOfC c) (c % 240)).has c = true)
    (hsub : ∀ d, d ∣ c → d % 4 = 1) : False := by
  by_cases hc55 : c < sieveOddB55
  · have hbd : bandOfC c = 0 := by unfold bandOfC; simp [hc55]
    rw [hbd] at hc
    exact hBuck_0_4 ha0 he hg ha16 hbo hco (Nat.zero_le b) (by dsimp only [sieveOddB55] at hc55; omega) ⟨⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩, by show a < sieveOddB55; omega, rfl⟩ hb hc hsub
  · by_cases hc62 : c < sieveOddB62
    · have hbd : bandOfC c = 1 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      exact hBuck_1_4 ha0 he hg ha16 hbo hco (hr55 (by omega)) (by dsimp only [sieveOddB62] at hc62; omega) ⟨⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩, by show a < sieveOddB62; omega, rfl⟩ hb hc hsub
    · have hbd : bandOfC c = 2 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      have hr := hr62 (by omega)
      exact hBuck_2_4 ha0 he hg ha16 hbo hco hr.1 (by dsimp only [sieveOddB] at hclt; omega) ⟨⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩, hr.2, rfl⟩ hb hc hsub

theorem oddSieve_b5 {a b c va ao : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hclt : c < sieveOddB)
    (hr55 : sieveOddB55 ≤ c → sieveOddBlo1 ≤ b)
    (hr62 : sieveOddB62 ≤ c → sieveOddBlo2 ≤ b ∧ a < sieveOddAhi2)
    (hva4 : 4 ≤ va) (hva64 : va ≤ 64) (hvap : va % 2 = 1) (haoo : ao % 2 = 1) (hae : a = 2 ^ va * ao)
    (hao_sq : (oSqAll (ao % 240)).has ao = true)
    (hb : (oSqAll (b % 240)).has b = true)
    (hc : (cNsBand (bandOfC c) (c % 240)).has c = true)
    (hsub : ∀ d, d ∣ c → d % 8 = 1 ∨ d % 8 = 3) : False := by
  by_cases hc55 : c < sieveOddB55
  · have hbd : bandOfC c = 0 := by unfold bandOfC; simp [hc55]
    rw [hbd] at hc
    exact hBuck_0_5 ha0 he hg ha16 hbo hco (Nat.zero_le b) (by dsimp only [sieveOddB55] at hc55; omega) ⟨⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩, by show a < sieveOddB55; omega, rfl⟩ hb hc hsub
  · by_cases hc62 : c < sieveOddB62
    · have hbd : bandOfC c = 1 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      exact hBuck_1_5 ha0 he hg ha16 hbo hco (hr55 (by omega)) (by dsimp only [sieveOddB62] at hc62; omega) ⟨⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩, by show a < sieveOddB62; omega, rfl⟩ hb hc hsub
    · have hbd : bandOfC c = 2 := by unfold bandOfC; simp [hc55, hc62]
      rw [hbd] at hc
      have hr := hr62 (by omega)
      exact hBuck_2_5 ha0 he hg ha16 hbo hco hr.1 (by dsimp only [sieveOddB] at hclt; omega) ⟨⟨va, ao, hva4, hva64, hvap, haoo, hae, hao_sq⟩, hr.2, rfl⟩ hb hc hsub

end JSP000780.Finite
