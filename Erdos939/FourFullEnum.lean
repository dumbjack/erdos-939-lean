module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace JSP000780.FourFullEnum

/-- The exact exponent-based definition of a 4-full (4-powerful) natural number. -/
def FourFull (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → 4 ≤ n.factorization p

/-- Canonical quotient exponent in the decomposition with residues 0,1,2,3 mod 4. -/
def quotientDigit (e : ℕ) : ℕ :=
  if e % 4 = 0 then e / 4 else (e - 4) / 4

/-- The residue digit for the exponent 5, 6, or 7. -/
def residueDigit (r e : ℕ) : ℕ :=
  if e % 4 = r then 1 else 0

/-- Restrict a coefficient function to the finite prime support of `n.factorization`. -/
noncomputable def onFactorizationSupport (n : ℕ) (g : ℕ → ℕ)
    (hg : ∀ p, n.factorization p = 0 → g p = 0) : ℕ →₀ ℕ :=
  Finsupp.onFinset n.factorization.support g (by
    intro p hp
    by_contra hnot
    have he0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
    exact (hp (hg p he0)).elim)

/-- Exponents of the unrestricted fourth-power base. -/
noncomputable def quotientPart (n : ℕ) : ℕ →₀ ℕ :=
  onFactorizationSupport n (fun p => quotientDigit (n.factorization p)) (by
    intro p hp
    simp [quotientDigit, hp])

/-- Exponents of the squarefree residue base `b_r`, for `r = 1,2,3`. -/
noncomputable def residuePart (n r : ℕ) (hr : 0 < r) : ℕ →₀ ℕ :=
  onFactorizationSupport n (fun p => residueDigit r (n.factorization p)) (by
    intro p hp
    simp [residueDigit, hp, (Nat.ne_of_gt hr).symm])

def partNumber (f : ℕ →₀ ℕ) : ℕ := f.prod (fun p e => p ^ e)

noncomputable def canonicalB4 (n : ℕ) : ℕ := partNumber (quotientPart n)
noncomputable def canonicalB5 (n : ℕ) : ℕ := partNumber (residuePart n 1 (by decide))
noncomputable def canonicalB6 (n : ℕ) : ℕ := partNumber (residuePart n 2 (by decide))
noncomputable def canonicalB7 (n : ℕ) : ℕ := partNumber (residuePart n 3 (by decide))

lemma onFactorizationSupport_support_subset (n : ℕ) (g : ℕ → ℕ)
    (hg : ∀ p, n.factorization p = 0 → g p = 0) :
    (onFactorizationSupport n g hg).support ⊆ n.factorization.support := by
  intro p hp
  by_contra hnot
  have he0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
  have hp' : (onFactorizationSupport n g hg) p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hgp : g p = 0 := hg p he0
  simp [onFactorizationSupport, Finsupp.onFinset_apply, hgp] at hp' 

lemma onFactorizationSupport_support_prime (n : ℕ) (g : ℕ → ℕ)
    (hg : ∀ p, n.factorization p = 0 → g p = 0)
    {p : ℕ} (hp : p ∈ (onFactorizationSupport n g hg).support) : p.Prime := by
  have hp' : p ∈ n.factorization.support := onFactorizationSupport_support_subset n g hg hp
  rw [Nat.support_factorization] at hp'
  exact Nat.prime_of_mem_primeFactors hp'

lemma partNumber_pos (f : ℕ →₀ ℕ) (hf : ∀ p ∈ f.support, p.Prime) : 0 < partNumber f := by
  unfold partNumber
  rw [Finsupp.prod]
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (hf p hp).pos _

lemma partNumber_factorization (f : ℕ →₀ ℕ) (hf : ∀ p ∈ f.support, p.Prime) :
    (partNumber f).factorization = f := by
  exact Nat.prod_pow_factorization_eq_self hf

lemma quotientPart_support_prime (n : ℕ) :
    ∀ p ∈ (quotientPart n).support, p.Prime := by
  intro p hp
  exact onFactorizationSupport_support_prime n _ (by
    intro p hp
    simp [quotientDigit, hp]) hp

lemma residuePart_support_prime (n r : ℕ) (hr : 0 < r) :
    ∀ p ∈ (residuePart n r hr).support, p.Prime := by
  intro p hp
  exact onFactorizationSupport_support_prime n _ (by
    intro p hp
    simp [residueDigit, hp, (Nat.ne_of_gt hr).symm]) hp

lemma quotientPart_number_pos (n : ℕ) : 0 < canonicalB4 n :=
  partNumber_pos _ (quotientPart_support_prime n)

lemma residuePart_number_pos (n r : ℕ) (hr : 0 < r) :
    0 < partNumber (residuePart n r hr) :=
  partNumber_pos _ (residuePart_support_prime n r hr)

lemma canonicalB4_pos (n : ℕ) : 0 < canonicalB4 n := quotientPart_number_pos n

lemma canonicalB5_pos (n : ℕ) : 0 < canonicalB5 n := by
  exact residuePart_number_pos n 1 (by decide)

lemma canonicalB6_pos (n : ℕ) : 0 < canonicalB6 n := by
  exact residuePart_number_pos n 2 (by decide)

lemma canonicalB7_pos (n : ℕ) : 0 < canonicalB7 n := by
  exact residuePart_number_pos n 3 (by decide)

lemma canonicalB4_factorization (n : ℕ) :
    (canonicalB4 n).factorization = quotientPart n := by
  exact partNumber_factorization _ (quotientPart_support_prime n)

lemma canonicalB5_factorization (n : ℕ) :
    (canonicalB5 n).factorization = residuePart n 1 (by decide) := by
  exact partNumber_factorization _ (residuePart_support_prime n 1 (by decide))

lemma canonicalB6_factorization (n : ℕ) :
    (canonicalB6 n).factorization = residuePart n 2 (by decide) := by
  exact partNumber_factorization _ (residuePart_support_prime n 2 (by decide))

lemma canonicalB7_factorization (n : ℕ) :
    (canonicalB7 n).factorization = residuePart n 3 (by decide) := by
  exact partNumber_factorization _ (residuePart_support_prime n 3 (by decide))

lemma exponent_decomposition {e : ℕ} (he : e = 0 ∨ 4 ≤ e) :
    e = 4 * quotientDigit e + 5 * residueDigit 1 e +
      6 * residueDigit 2 e + 7 * residueDigit 3 e := by
  have hm := Nat.mod_add_div e 4
  have hmod : e % 4 < 4 := Nat.mod_lt _ (by decide)
  have hcases : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;>
    simp [quotientDigit, residueDigit, h] at * <;> omega


lemma canonicalB5_squarefree (n : ℕ) : Squarefree (canonicalB5 n) := by
  apply (Nat.squarefree_iff_factorization_le_one (Nat.ne_of_gt (canonicalB5_pos n))).2
  intro p
  rw [canonicalB5_factorization]
  by_cases h : n.factorization p % 4 = 1 <;>
    simp [residuePart, onFactorizationSupport, Finsupp.onFinset_apply, residueDigit, h]

lemma canonicalB6_squarefree (n : ℕ) : Squarefree (canonicalB6 n) := by
  apply (Nat.squarefree_iff_factorization_le_one (Nat.ne_of_gt (canonicalB6_pos n))).2
  intro p
  rw [canonicalB6_factorization]
  by_cases h : n.factorization p % 4 = 2 <;>
    simp [residuePart, onFactorizationSupport, Finsupp.onFinset_apply, residueDigit, h]

lemma canonicalB7_squarefree (n : ℕ) : Squarefree (canonicalB7 n) := by
  apply (Nat.squarefree_iff_factorization_le_one (Nat.ne_of_gt (canonicalB7_pos n))).2
  intro p
  rw [canonicalB7_factorization]
  by_cases h : n.factorization p % 4 = 3 <;>
    simp [residuePart, onFactorizationSupport, Finsupp.onFinset_apply, residueDigit, h]

lemma residueBases_coprime (n r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    Nat.Coprime (partNumber (residuePart n r hr)) (partNumber (residuePart n s hs)) := by
  by_contra hcop
  rcases (Nat.Prime.not_coprime_iff_dvd).mp hcop with ⟨p, hp, hpr, hps⟩
  have hpr_pos := hp.factorization_pos_of_dvd
    (ne_of_gt (partNumber_pos _ (residuePart_support_prime n r hr))) hpr
  have hps_pos := hp.factorization_pos_of_dvd
    (ne_of_gt (partNumber_pos _ (residuePart_support_prime n s hs))) hps
  rw [partNumber_factorization _ (residuePart_support_prime n r hr)] at hpr_pos
  rw [partNumber_factorization _ (residuePart_support_prime n s hs)] at hps_pos
  have hremr : n.factorization p % 4 = r := by
    by_contra hne
    simp [residuePart, onFactorizationSupport, Finsupp.onFinset_apply, residueDigit, hne] at hpr_pos
  have hrems : n.factorization p % 4 = s := by
    by_contra hne
    simp [residuePart, onFactorizationSupport, Finsupp.onFinset_apply, residueDigit, hne] at hps_pos
  exact hrs (hremr.symm.trans hrems)

lemma canonicalB5_coprime_B6 (n : ℕ) : Nat.Coprime (canonicalB5 n) (canonicalB6 n) := by
  simpa [canonicalB5, canonicalB6] using residueBases_coprime n 1 2 (by decide) (by decide) (by decide)

lemma canonicalB5_coprime_B7 (n : ℕ) : Nat.Coprime (canonicalB5 n) (canonicalB7 n) := by
  simpa [canonicalB5, canonicalB7] using residueBases_coprime n 1 3 (by decide) (by decide) (by decide)

lemma canonicalB6_coprime_B7 (n : ℕ) : Nat.Coprime (canonicalB6 n) (canonicalB7 n) := by
  simpa [canonicalB6, canonicalB7] using residueBases_coprime n 2 3 (by decide) (by decide) (by decide)

lemma factorization_decomposition (n : ℕ) (hn : FourFull n) :
    n.factorization = 4 • quotientPart n + 5 • residuePart n 1 (by decide) +
      6 • residuePart n 2 (by decide) + 7 • residuePart n 3 (by decide) := by
  ext p
  have he : n.factorization p = 0 ∨ 4 ≤ n.factorization p := by
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ n
      · exact Or.inr (hn p hp hpd)
      · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hpd)
    · exact Or.inl (Nat.factorization_eq_zero_of_not_prime n hp)
  have h := exponent_decomposition he
  simpa [quotientPart, residuePart, onFactorizationSupport, Finsupp.onFinset_apply] using h

lemma canonicalProduct_factorization (n : ℕ) :
    (canonicalB4 n ^ 4 * canonicalB5 n ^ 5 * canonicalB6 n ^ 6 * canonicalB7 n ^ 7).factorization =
      4 • quotientPart n + 5 • residuePart n 1 (by decide) +
        6 • residuePart n 2 (by decide) + 7 • residuePart n 3 (by decide) := by
  simp [Nat.factorization_mul, Nat.factorization_pow,
    canonicalB4_factorization, canonicalB5_factorization,
    canonicalB6_factorization, canonicalB7_factorization,
    ne_of_gt (canonicalB4_pos n), ne_of_gt (canonicalB5_pos n),
    ne_of_gt (canonicalB6_pos n), ne_of_gt (canonicalB7_pos n)]


lemma factorization_fourPowerProduct (b4 b5 b6 b7 : ℕ)
    (hb4 : b4 ≠ 0) (hb5 : b5 ≠ 0) (hb6 : b6 ≠ 0) (hb7 : b7 ≠ 0) :
    (b4 ^ 4 * b5 ^ 5 * b6 ^ 6 * b7 ^ 7).factorization =
      4 • b4.factorization + 5 • b5.factorization +
        6 • b6.factorization + 7 • b7.factorization := by
  simp [Nat.factorization_mul, Nat.factorization_pow, hb4, hb5, hb6, hb7]

lemma fourFull_ne_zero {n : ℕ} (hn : FourFull n) : n ≠ 0 := by
  intro h0
  subst n
  have h := hn 2 Nat.prime_two (dvd_zero 2)
  simp at h

lemma fourFull_of_fourPowerProduct (b4 b5 b6 b7 : ℕ)
    (hb4 : 0 < b4) (hb5 : 0 < b5) (hb6 : 0 < b6) (hb7 : 0 < b7) :
    FourFull (b4 ^ 4 * b5 ^ 5 * b6 ^ 6 * b7 ^ 7) := by
  intro p hp hpd
  have hprod : 0 < b4 ^ 4 * b5 ^ 5 * b6 ^ 6 * b7 ^ 7 := by positivity
  have hval := hp.factorization_pos_of_dvd (ne_of_gt hprod) hpd
  have hfac := factorization_fourPowerProduct b4 b5 b6 b7
    (ne_of_gt hb4) (ne_of_gt hb5) (ne_of_gt hb6) (ne_of_gt hb7)
  rw [hfac] at hval
  simp only [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul] at hval
  rw [hfac]
  simp only [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul]
  by_cases h4 : p ∣ b4
  · have h4pos := hp.factorization_pos_of_dvd (ne_of_gt hb4) h4
    omega
  · have h4zero := Nat.factorization_eq_zero_of_not_dvd h4
    rw [h4zero] at hval ⊢
    by_cases h5 : p ∣ b5
    · have h5pos := hp.factorization_pos_of_dvd (ne_of_gt hb5) h5
      omega
    · have h5zero := Nat.factorization_eq_zero_of_not_dvd h5
      rw [h5zero] at hval ⊢
      by_cases h6 : p ∣ b6
      · have h6pos := hp.factorization_pos_of_dvd (ne_of_gt hb6) h6
        omega
      · have h6zero := Nat.factorization_eq_zero_of_not_dvd h6
        rw [h6zero] at hval ⊢
        by_cases h7 : p ∣ b7
        · have h7pos := hp.factorization_pos_of_dvd (ne_of_gt hb7) h7
          omega
        · have h7zero := Nat.factorization_eq_zero_of_not_dvd h7
          rw [h7zero] at hval ⊢
          omega


def CanonicalCondition (b4 b5 b6 b7 : ℕ) : Prop :=
  0 < b4 ∧ 0 < b5 ∧ 0 < b6 ∧ 0 < b7 ∧
  Squarefree b5 ∧ Squarefree b6 ∧ Squarefree b7 ∧
  Nat.Coprime b5 b6 ∧ Nat.Coprime b5 b7 ∧ Nat.Coprime b6 b7

lemma canonicalProduct_pos (n : ℕ) :
    0 < canonicalB4 n ^ 4 * canonicalB5 n ^ 5 * canonicalB6 n ^ 6 * canonicalB7 n ^ 7 := by
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (pow_pos (canonicalB4_pos n) 4) (pow_pos (canonicalB5_pos n) 5))
    (pow_pos (canonicalB6_pos n) 6)) (pow_pos (canonicalB7_pos n) 7)

theorem fourFull_exists_canonical {n : ℕ} (hn : FourFull n) :
    ∃ b4 b5 b6 b7,
      n = b4 ^ 4 * b5 ^ 5 * b6 ^ 6 * b7 ^ 7 ∧ CanonicalCondition b4 b5 b6 b7 := by
  refine ⟨canonicalB4 n, canonicalB5 n, canonicalB6 n, canonicalB7 n, ?_⟩
  constructor
  · have hfac :
        (canonicalB4 n ^ 4 * canonicalB5 n ^ 5 * canonicalB6 n ^ 6 * canonicalB7 n ^ 7).factorization =
          n.factorization := by
      rw [canonicalProduct_factorization, factorization_decomposition n hn]
    exact Nat.eq_of_factorization_eq' (fourFull_ne_zero hn)
      (ne_of_gt (canonicalProduct_pos n)) hfac.symm
  · exact ⟨canonicalB4_pos n, canonicalB5_pos n, canonicalB6_pos n, canonicalB7_pos n,
      canonicalB5_squarefree n, canonicalB6_squarefree n, canonicalB7_squarefree n,
      canonicalB5_coprime_B6 n, canonicalB5_coprime_B7 n, canonicalB6_coprime_B7 n⟩

theorem fourFull_iff_canonical (n : ℕ) :
    FourFull n ↔
      ∃ b4 b5 b6 b7,
        n = b4 ^ 4 * b5 ^ 5 * b6 ^ 6 * b7 ^ 7 ∧ CanonicalCondition b4 b5 b6 b7 := by
  constructor
  · exact fourFull_exists_canonical
  · rintro ⟨b4, b5, b6, b7, hEq, hcond⟩
    rcases hcond with ⟨hb4, hb5, hb6, hb7, hsq5, hsq6, hsq7, hcop56, hcop57, hcop67⟩
    rw [hEq]
    exact fourFull_of_fourPowerProduct b4 b5 b6 b7 hb4 hb5 hb6 hb7



lemma quotientPart_apply (n p : ℕ) :
    quotientPart n p = quotientDigit (n.factorization p) := by
  by_cases hp : p ∈ n.factorization.support
  · simp [quotientPart, onFactorizationSupport, Finsupp.onFinset_apply]
  · have hzero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [quotientPart, onFactorizationSupport, Finsupp.onFinset_apply,
      quotientDigit, hzero]

lemma residuePart_apply (n r p : ℕ) (hr : 0 < r) :
    residuePart n r hr p = residueDigit r (n.factorization p) := by
  by_cases hp : p ∈ n.factorization.support
  · simp [residuePart, onFactorizationSupport, Finsupp.onFinset_apply]
  · have hzero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [residuePart, onFactorizationSupport, Finsupp.onFinset_apply,
      residueDigit, hzero, (Nat.ne_of_gt hr).symm]

lemma coprime_factorization_exclusive {a b p : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    a.factorization p = 0 ∨ b.factorization p = 0 := by
  by_cases hpa : a.factorization p = 0
  · exact Or.inl hpa
  · right
    by_contra hpb
    have hpa_dvd : p ∣ a :=
      (hp.dvd_iff_one_le_factorization (ne_of_gt ha)).2 (by omega)
    have hpb_dvd : p ∣ b :=
      (hp.dvd_iff_one_le_factorization (ne_of_gt hb)).2 (by omega)
    have hnot : ¬ Nat.Coprime a b :=
      (Nat.Prime.not_coprime_iff_dvd).2 ⟨p, hp, hpa_dvd, hpb_dvd⟩
    exact hnot hab

lemma coprime_factorization_exclusive' {a b p : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    a.factorization p = 0 ∨ b.factorization p = 0 := by
  by_cases hp : p.Prime
  · exact coprime_factorization_exclusive hp ha hb hab
  · exact Or.inl (Nat.factorization_eq_zero_of_not_prime a hp)

lemma residue_digits_recover {e x4 x5 x6 x7 : ℕ}
    (he : e = 4 * x4 + 5 * x5 + 6 * x6 + 7 * x7)
    (hx5 : x5 ≤ 1) (hx6 : x6 ≤ 1) (hx7 : x7 ≤ 1)
    (h56 : x5 = 0 ∨ x6 = 0)
    (h57 : x5 = 0 ∨ x7 = 0)
    (h67 : x6 = 0 ∨ x7 = 0) :
    quotientDigit e = x4 ∧ residueDigit 1 e = x5 ∧
      residueDigit 2 e = x6 ∧ residueDigit 3 e = x7 := by
  have hx5' : x5 = 0 ∨ x5 = 1 := by omega
  have hx6' : x6 = 0 ∨ x6 = 1 := by omega
  have hx7' : x7 = 0 ∨ x7 = 1 := by omega
  unfold quotientDigit residueDigit
  split_ifs <;> omega

/-- The four bases in a canonical factorization are uniquely determined. -/
theorem canonical_factorization_unique {n b4 b5 b6 b7 : ℕ}
    (hEq : n = b4 ^ 4 * b5 ^ 5 * b6 ^ 6 * b7 ^ 7)
    (hcond : CanonicalCondition b4 b5 b6 b7) :
    canonicalB4 n = b4 ∧ canonicalB5 n = b5 ∧
      canonicalB6 n = b6 ∧ canonicalB7 n = b7 := by
  rcases hcond with ⟨hb4, hb5, hb6, hb7, hsq5, hsq6, hsq7,
    hcop56, hcop57, hcop67⟩
  have hfac : n.factorization =
      4 • b4.factorization + 5 • b5.factorization +
        6 • b6.factorization + 7 • b7.factorization := by
    rw [hEq]
    exact factorization_fourPowerProduct b4 b5 b6 b7
      (ne_of_gt hb4) (ne_of_gt hb5) (ne_of_gt hb6) (ne_of_gt hb7)
  have hq : quotientPart n = b4.factorization := by
    ext p
    have he : n.factorization p =
        4 * b4.factorization p + 5 * b5.factorization p +
          6 * b6.factorization p + 7 * b7.factorization p := by
      have h := congrArg (fun f : ℕ →₀ ℕ => f p) hfac
      simpa [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul] using h
    have hd := residue_digits_recover he
      (hsq5.natFactorization_le_one p)
      (hsq6.natFactorization_le_one p)
      (hsq7.natFactorization_le_one p)
      (coprime_factorization_exclusive' hb5 hb6 hcop56)
      (coprime_factorization_exclusive' hb5 hb7 hcop57)
      (coprime_factorization_exclusive' hb6 hb7 hcop67)
    rw [quotientPart_apply]
    exact hd.1
  have h5 : residuePart n 1 (by decide) = b5.factorization := by
    ext p
    have he : n.factorization p =
        4 * b4.factorization p + 5 * b5.factorization p +
          6 * b6.factorization p + 7 * b7.factorization p := by
      have h := congrArg (fun f : ℕ →₀ ℕ => f p) hfac
      simpa [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul] using h
    have hd := residue_digits_recover he
      (hsq5.natFactorization_le_one p)
      (hsq6.natFactorization_le_one p)
      (hsq7.natFactorization_le_one p)
      (coprime_factorization_exclusive' hb5 hb6 hcop56)
      (coprime_factorization_exclusive' hb5 hb7 hcop57)
      (coprime_factorization_exclusive' hb6 hb7 hcop67)
    rw [residuePart_apply]
    exact hd.2.1
  have h6 : residuePart n 2 (by decide) = b6.factorization := by
    ext p
    have he : n.factorization p =
        4 * b4.factorization p + 5 * b5.factorization p +
          6 * b6.factorization p + 7 * b7.factorization p := by
      have h := congrArg (fun f : ℕ →₀ ℕ => f p) hfac
      simpa [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul] using h
    have hd := residue_digits_recover he
      (hsq5.natFactorization_le_one p)
      (hsq6.natFactorization_le_one p)
      (hsq7.natFactorization_le_one p)
      (coprime_factorization_exclusive' hb5 hb6 hcop56)
      (coprime_factorization_exclusive' hb5 hb7 hcop57)
      (coprime_factorization_exclusive' hb6 hb7 hcop67)
    rw [residuePart_apply]
    exact hd.2.2.1
  have h7 : residuePart n 3 (by decide) = b7.factorization := by
    ext p
    have he : n.factorization p =
        4 * b4.factorization p + 5 * b5.factorization p +
          6 * b6.factorization p + 7 * b7.factorization p := by
      have h := congrArg (fun f : ℕ →₀ ℕ => f p) hfac
      simpa [Finsupp.add_apply, Finsupp.nsmul_apply, nsmul_eq_mul] using h
    have hd := residue_digits_recover he
      (hsq5.natFactorization_le_one p)
      (hsq6.natFactorization_le_one p)
      (hsq7.natFactorization_le_one p)
      (coprime_factorization_exclusive' hb5 hb6 hcop56)
      (coprime_factorization_exclusive' hb5 hb7 hcop57)
      (coprime_factorization_exclusive' hb6 hb7 hcop67)
    rw [residuePart_apply]
    exact hd.2.2.2
  have hB4 : (canonicalB4 n).factorization = b4.factorization := by
    rw [canonicalB4_factorization, hq]
  have hB5 : (canonicalB5 n).factorization = b5.factorization := by
    rw [canonicalB5_factorization, h5]
  have hB6 : (canonicalB6 n).factorization = b6.factorization := by
    rw [canonicalB6_factorization, h6]
  have hB7 : (canonicalB7 n).factorization = b7.factorization := by
    rw [canonicalB7_factorization, h7]
  exact ⟨Nat.eq_of_factorization_eq' (ne_of_gt (canonicalB4_pos n))
      (ne_of_gt hb4) hB4,
    Nat.eq_of_factorization_eq' (ne_of_gt (canonicalB5_pos n))
      (ne_of_gt hb5) hB5,
    Nat.eq_of_factorization_eq' (ne_of_gt (canonicalB6_pos n))
      (ne_of_gt hb6) hB6,
    Nat.eq_of_factorization_eq' (ne_of_gt (canonicalB7_pos n))
      (ne_of_gt hb7) hB7⟩

end JSP000780.FourFullEnum
