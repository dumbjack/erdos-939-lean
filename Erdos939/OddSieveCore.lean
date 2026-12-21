module
public import Erdos939.Mask50Core

@[expose] public section

/-!
# Pure-Kernel Odd-`c` Sieve Core (`r31_parallel_push`)

Imports only `Mask50Core` (zero Mathlib). Provides:
1. Exact constants matching `OddCutoff.lean` (`sieveOddB`, `sieveOddPrimes271`, `sieveOddFamilies`).
2. `KeyListTree` (collision-safe residue-to-list lookup) and `maskOfFast` (`1 <<< x`), plus
   chunked `diffCertList`, `revDiffCertList`, `sumCertList`, and `sumCertListSkip5` soundness.
3. Bitmask subset propagation (`m1 &&& m2 = m1`), `stripTwos`, and `orbit15` invariant helpers so
   even `A` membership avoids storing any `A` `SearchTree`.
4. Banded `shiftsInBandOK` verification, `oddFamilySliceOK` (splitting `C` into 3 bands and
   `C_sq_roots`), `fast_cover_odd_sq`, `fast_cover_odd_ns` (skipping `y = 1 ∧ w = 1`),
   `fast_cover_odd_small`, `bandSplitOK`, and witness-based `coverSubgroup`.
-/

set_option autoImplicit false

namespace JSP000780.Finite

/-- Strict upper bound `oddB` (`2 ^ 6483 ≤ oddB ^ 100`), matching `OddCutoff.oddB`. -/
def sieveOddB : Nat := 32792506922539074408

/-- `⌊√(oddB - 1)⌋ = 5726474213` (`XMAX ^ 2 < oddB ≤ (XMAX + 1) ^ 2`). -/
def sieveOddXMAX : Nat := 5726474213

/-- Band 0/1 cutoff `2 ^ 55`. -/
def sieveOddB55 : Nat := 2 ^ 55

/-- Band 1/2 cutoff `2 ^ 62`. -/
def sieveOddB62 : Nat := 2 ^ 62

/-- Band 1 lower bound on `b`: `100 * b > 2 ^ 55 ↔ sieveOddBlo1 ≤ b`. -/
def sieveOddBlo1 : Nat := 360287970189640

/-- Band 2 lower bound on `b`: `10 * b > 2 ^ 62 ↔ sieveOddBlo2 ≤ b`. -/
def sieveOddBlo2 : Nat := 461168601842738791

/-- Band 2 upper bound on `a`: `10 * a < 9 * oddB → a < sieveOddAhi2`. -/
def sieveOddAhi2 : Nat := 29513256230285166968

/-- The 57 odd primes `≤ 271`, matching `OddCutoff.oddPrimes271`. -/
def sieveOddPrimes271 : List Nat := [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
    131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
    211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271
  ]

/-- Decidable squarefree check up to `271`, matching `OddCutoff.sqfree271`. -/
def sieveSqfree271 (x : Nat) : Bool :=
  sieveOddPrimes271.all fun p => decide (x % (p * p) ≠ 0)

/-- The 77 surviving `(y, z, w, u, t, xlo, xhi)` families, matching `OddCutoff.oddFamilies`. -/
def sieveOddFamilies : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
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

/-! ### Fast `maskOfFast`, `shortlistOKFast`, and collision-safe `KeyListTree` -/

/-- Bitset encoding using `1 <<< x` (avoids `exponentiation.threshold` warnings on `2 ^ x`). -/
def maskOfFast (xs : List Nat) : Nat :=
  xs.foldr (fun x m => (1 <<< x) ||| m) 0

theorem maskOfFast_sound (xs : List Nat) (i : Nat) (h : (maskOfFast xs).testBit i = true) :
    i ∈ xs := by
  induction xs with
  | nil => simp [maskOfFast] at h
  | cons x xs ih =>
    rw [maskOfFast, List.foldr_cons, ← maskOfFast, Nat.testBit_or, Nat.shiftLeft_eq,
      Nat.one_mul, Nat.testBit_two_pow, Bool.or_eq_true] at h
    rcases h with hx | hx
    · exact List.mem_cons.mpr (Or.inl (of_decide_eq_true hx).symm)
    · exact List.mem_cons.mpr (Or.inr (ih hx))

/-- Exact modular-intersection shortlist check using `maskOfFast`. -/
def shortlistOKFast (M em bm k : Nat) (js : List Nat) : Bool :=
  decide (bm &&& rotateR M em k = maskOfFast js)

theorem shortlistFast_sound {M em bm k j : Nat} {js : List Nat}
    (hk : k < M) (hj : j < M) (hb : bm.testBit j = true)
    (he : em.testBit ((j + k) % M) = true) (h : shortlistOKFast M em bm k js = true) :
    j ∈ js := by
  have hh : bm &&& rotateR M em k = maskOfFast js := of_decide_eq_true h
  apply maskOfFast_sound
  rw [← hh, Nat.testBit_and, hb, rotateR_sound hk hj he]
  rfl

/-- Collision-safe mapping from residue keys to lists of candidates. -/
inductive KeyListTree where
  | empty
  | node (key : Nat) (values : List Nat) (left right : KeyListTree)

def KeyListTree.get (t : KeyListTree) (n : Nat) : List Nat :=
  match t with
  | .empty => []
  | .node k vs l r => if n = k then vs else if n < k then l.get n else r.get n

/-- Certify a bucket bitmask and collision-safe `KeyListTree` over `xs`. -/
def bucketOKList (M mask : Nat) (K : KeyListTree) (xs : List Nat) : Bool :=
  xs.all fun n => bitAtFast mask (n % M) && (K.get (n % M)).any (fun v => decide (v = n))

theorem bucketOKList_sound {M mask : Nat} {K : KeyListTree} {xs : List Nat}
    (h : bucketOKList M mask K xs = true) {n : Nat} (hn : n ∈ xs) :
    mask.testBit (n % M) = true ∧ n ∈ K.get (n % M) := by
  have h' := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h n hn)
  obtain ⟨v, hv, hveq⟩ := List.any_eq_true.mp h'.2
  exact ⟨(bitAtFast_testBit _ _).symm ▸ h'.1, (of_decide_eq_true hveq) ▸ hv⟩

/-- Combine slice checks into `list.all p = true` without duplicating the full list. -/
theorem all_of_chunks {p : Nat → Bool} {xs : List Nat}
    (step : Nat) (hstep : 0 < step) (k : Nat) (hk : xs.length ≤ k * step)
    (h : ∀ i, i < k → ((xs.drop (i * step)).take step).all p = true) :
    xs.all p = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi : j / step < k :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hj (by rw [Nat.mul_comm]; exact hk))
  have hmod : j % step < step := Nat.mod_lt j hstep
  have hdiv : (j / step) * step + j % step = j := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod j step
  have hlen : j % step < ((xs.drop ((j / step) * step)).take step).length := by
    rw [List.length_take, List.length_drop]; omega
  have hmem : ((xs.drop ((j / step) * step)).take step)[j % step]'hlen ∈
      (xs.drop ((j / step) * step)).take step := List.getElem_mem hlen
  have hget := List.all_eq_true.mp (h (j / step) hi) _ hmem
  rw [List.getElem_take, List.getElem_drop] at hget
  simpa only [hdiv] using hget

theorem all_of_chunks_list {α : Type} {p : α → Bool} {xs : List α}
    (step : Nat) (hstep : 0 < step) (k : Nat) (hk : xs.length ≤ k * step)
    (h : ∀ i, i < k → ((xs.drop (i * step)).take step).all p = true) :
    xs.all p = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi : j / step < k :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hj (by rw [Nat.mul_comm]; exact hk))
  have hmod : j % step < step := Nat.mod_lt j hstep
  have hdiv : (j / step) * step + j % step = j := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod j step
  have hlen : j % step < ((xs.drop ((j / step) * step)).take step).length := by
    rw [List.length_take, List.length_drop]; omega
  have hmem : ((xs.drop ((j / step) * step)).take step)[j % step]'hlen ∈
      (xs.drop ((j / step) * step)).take step := List.getElem_mem hlen
  have hget := List.all_eq_true.mp (h (j / step) hi) _ hmem
  rw [List.getElem_take, List.getElem_drop] at hget
  simpa only [hdiv] using hget

theorem bucketOKList_of_chunks {M mask : Nat} {K : KeyListTree} {xs : List Nat}
    (step : Nat) (hstep : 0 < step) (k : Nat) (hk : xs.length ≤ k * step)
    (h : ∀ i, i < k → bucketOKList M mask K ((xs.drop (i * step)).take step) = true) :
    bucketOKList M mask K xs = true :=
  all_of_chunks step hstep k hk h

/-! ### Uniform `NoCoprimeDiff` & collision-safe forward/reverse/sum certificates -/

/-- No pair `(b, c)` with `b ∈ bs`, `c ∈ cs`, `b < c`, and `P (c - b)` is coprime. -/
def NoCoprimeDiff (P : Nat → Prop) (bs cs : List Nat) : Prop :=
  ∀ b, b ∈ bs → ∀ c, c ∈ cs → b < c → P (c - b) → b.gcd c ≠ 1

theorem noCoprimeDiff_empty_left {P : Nat → Prop} {cs : List Nat} :
    NoCoprimeDiff P [] cs := fun _ h => nomatch h

theorem noCoprimeDiff_empty_right {P : Nat → Prop} {bs : List Nat} :
    NoCoprimeDiff P bs [] := fun _ _ _ h => nomatch h

theorem noCoprimeDiff_mono {P Q : Nat → Prop} {bs cs : List Nat}
    (hPQ : ∀ a, Q a → P a) (h : NoCoprimeDiff P bs cs) : NoCoprimeDiff Q bs cs :=
  fun b hb c hc hlt hq => h b hb c hc hlt (hPQ _ hq)

theorem noCoprimeDiff_of_diffRows {P : Nat → Prop} {E : Nat → Bool} {bs cs : List Nat}
    (hPE : ∀ a, P a → E a = true) (h : diffRows E bs cs = true) :
    NoCoprimeDiff P bs cs :=
  fun _ hb _ hc hlt hp => diffRows_sound h hb hc hlt (hPE _ hp)

def diffCertList (M em bm : Nat) (E : Nat → Bool) (K : KeyListTree) (b : Nat) (js : List Nat) :
    Bool :=
  shortlistOKFast M em bm (diffShift M b) js &&
  js.all fun j => (K.get j).all fun c =>
    if b < c then if E (c - b) then decide (b.gcd c ≠ 1) else true else true

def allDiffCertsList (M em bm : Nat) (E : Nat → Bool) (K : KeyListTree)
    (rows : List (Nat × List Nat)) : Bool :=
  rows.all fun row => diffCertList M em bm E K row.1 row.2

theorem allDiffCertsList_sound {M em bm : Nat} {E : Nat → Bool} {K : KeyListTree}
    {rows : List (Nat × List Nat)} {cs : List Nat}
    (hM : 0 < M) (hc : bucketOKList M bm K cs = true)
    (h : allDiffCertsList M em bm E K rows = true) :
    NoCoprimeDiff (fun a => maskedEven M em E a = true) (rows.map Prod.fst) cs := by
  intro b hb c hcm hlt he
  obtain ⟨row, hrm, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hbit_c, hKc⟩ := bucketOKList_sound hc hcm
  have hh := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h row hrm)
  have hbit_e := maskedEven_bit he
  rw [diff_mod_shift M row.1 c hM (by omega)] at hbit_e
  have hjm := shortlistFast_sound (Nat.mod_lt _ hM) (Nat.mod_lt c hM) hbit_c hbit_e hh.1
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hh.2 _ hjm) c hKc
  have het : E (c - row.1) = true := ((Bool.and_eq_true _ _).mp he).2
  simpa [hlt, het] using hchk

theorem noCoprimeDiff_of_fwd_chunks {M em bm : Nat} {E : Nat → Bool} {K : KeyListTree}
    {bs cs : List Nat} (hM : 0 < M) (hc : bucketOKList M bm K cs = true)
    (chunks : List (List (Nat × List Nat)))
    (hch : ∀ ch ∈ chunks, allDiffCertsList M em bm E K ch = true)
    (heq : bs = chunks.flatMap (List.map Prod.fst)) :
    NoCoprimeDiff (fun a => maskedEven M em E a = true) bs cs := by
  rw [heq]
  intro b hb c hcm hlt he
  obtain ⟨ch, hchm, hbm⟩ := List.mem_flatMap.mp hb
  exact allDiffCertsList_sound hM hc (hch ch hchm) b hbm c hcm hlt he

def revDiffCertList (M emRev bm : Nat) (E : Nat → Bool) (K : KeyListTree)
    (c : Nat) (js : List Nat) : Bool :=
  shortlistOKFast M emRev bm (diffShift M c) js &&
  js.all fun j => (K.get j).all fun b =>
    if b < c then if E (c - b) then decide (b.gcd c ≠ 1) else true else true

def allRevDiffCertsList (M emRev bm : Nat) (E : Nat → Bool) (K : KeyListTree)
    (rows : List (Nat × List Nat)) : Bool :=
  rows.all fun row => revDiffCertList M emRev bm E K row.1 row.2

theorem allRevDiffCertsList_sound {M emRev bm : Nat} {E : Nat → Bool} {K : KeyListTree}
    {rows : List (Nat × List Nat)} {bs : List Nat}
    (hM : 0 < M) (hb : bucketOKList M bm K bs = true)
    (h : allRevDiffCertsList M emRev bm E K rows = true) :
    NoCoprimeDiff (fun a => maskedEvenRev M emRev E a = true) bs (rows.map Prod.fst) := by
  intro b hbm c hc hlt he
  obtain ⟨row, hrm, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hbit_b, hKb⟩ := bucketOKList_sound hb hbm
  have hh := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h row hrm)
  have hme := (Bool.and_eq_true _ _).mp he
  have hbit_e : emRev.testBit (diffShift M (row.1 - b)) = true :=
    (bitAtFast_testBit _ _).symm ▸ hme.1
  rw [rev_diff_mod_shift M b row.1 hM (by omega)] at hbit_e
  have hjm := shortlistFast_sound (Nat.mod_lt _ hM) (Nat.mod_lt b hM) hbit_b hbit_e hh.1
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hh.2 _ hjm) b hKb
  simpa [hlt, hme.2] using hchk

theorem noCoprimeDiff_of_rev_chunks {M emRev bm : Nat} {E : Nat → Bool} {K : KeyListTree}
    {bs cs : List Nat} (hM : 0 < M) (hb : bucketOKList M bm K bs = true)
    (chunks : List (List (Nat × List Nat)))
    (hch : ∀ ch ∈ chunks, allRevDiffCertsList M emRev bm E K ch = true)
    (heq : cs = chunks.flatMap (List.map Prod.fst)) :
    NoCoprimeDiff (fun a => maskedEvenRev M emRev E a = true) bs cs := by
  rw [heq]
  intro b hbm c hc hlt he
  obtain ⟨ch, hchm, hcm⟩ := List.mem_flatMap.mp hc
  exact allRevDiffCertsList_sound hM hb (hch ch hchm) b hbm c hcm hlt he

/-- Collision-safe sum certificate (for Case 2). -/
def sumCertList (M em bm : Nat) (E : Nat → Bool) (K : KeyListTree) (a : Nat) (js : List Nat) :
    Bool :=
  shortlistOKFast M em bm (a % M) js &&
  js.all fun j => (K.get j).all fun b =>
    if E (a + b) then decide (a.gcd b ≠ 1) else true

def allSumCertsList (M em bm : Nat) (E : Nat → Bool) (K : KeyListTree)
    (rows : List (Nat × List Nat)) : Bool :=
  rows.all fun row => sumCertList M em bm E K row.1 row.2

theorem allSumCertsList_sound {M em bm : Nat} {E : Nat → Bool} {K : KeyListTree}
    {rows : List (Nat × List Nat)} {bs : List Nat}
    (hM : 0 < M) (hb : bucketOKList M bm K bs = true)
    (h : allSumCertsList M em bm E K rows = true)
    {a b : Nat} (ha : a ∈ rows.map Prod.fst) (hbm : b ∈ bs)
    (he : maskedEven M em E (a + b) = true) : a.gcd b ≠ 1 := by
  obtain ⟨row, hrm, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hbit_b, hKb⟩ := bucketOKList_sound hb hbm
  have hh := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h row hrm)
  have hbit_e := maskedEven_bit he
  have hmod : (row.1 + b) % M = (b % M + row.1 % M) % M := by rw [Nat.add_mod, Nat.add_comm]
  rw [hmod] at hbit_e
  have hjm := shortlistFast_sound (Nat.mod_lt _ hM) (Nat.mod_lt b hM) hbit_b hbit_e hh.1
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hh.2 _ hjm) b hKb
  have het : E (row.1 + b) = true := ((Bool.and_eq_true _ _).mp he).2
  simpa [het] using hchk

/-- Collision-safe sum certificate allowing `|a - b|` exactly divisible by `5` (for Case 1). -/
def absDiff (a b : Nat) : Nat := if a < b then b - a else a - b

def sumCertListSkip5 (M em bm : Nat) (E : Nat → Bool) (K : KeyListTree)
    (a : Nat) (js : List Nat) : Bool :=
  shortlistOKFast M em bm (a % M) js &&
  js.all fun j => (K.get j).all fun b =>
    if E (a + b) then
      decide (a.gcd b ≠ 1) || decide (absDiff a b % 5 = 0 ∧ absDiff a b % 25 ≠ 0)
    else true

def allSumCertsListSkip5 (M em bm : Nat) (E : Nat → Bool) (K : KeyListTree)
    (rows : List (Nat × List Nat)) : Bool :=
  rows.all fun row => sumCertListSkip5 M em bm E K row.1 row.2

theorem allSumCertsListSkip5_sound {M em bm : Nat} {E : Nat → Bool} {K : KeyListTree}
    {rows : List (Nat × List Nat)} {bs : List Nat}
    (hM : 0 < M) (hb : bucketOKList M bm K bs = true)
    (h : allSumCertsListSkip5 M em bm E K rows = true)
    {a b : Nat} (ha : a ∈ rows.map Prod.fst) (hbm : b ∈ bs)
    (he : maskedEven M em E (a + b) = true) (hcop : a.gcd b = 1) :
    absDiff a b % 5 = 0 ∧ absDiff a b % 25 ≠ 0 := by
  obtain ⟨row, hrm, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hbit_b, hKb⟩ := bucketOKList_sound hb hbm
  have hh := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h row hrm)
  have hbit_e := maskedEven_bit he
  have hmod : (row.1 + b) % M = (b % M + row.1 % M) % M := by rw [Nat.add_mod, Nat.add_comm]
  rw [hmod] at hbit_e
  have hjm := shortlistFast_sound (Nat.mod_lt _ hM) (Nat.mod_lt b hM) hbit_b hbit_e hh.1
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hh.2 _ hjm) b hKb
  have het : E (row.1 + b) = true := ((Bool.and_eq_true _ _).mp he).2
  simp [het, hcop] at hchk
  exact hchk

/-! ### Bitmask subset propagation -/

theorem bitAtFast_of_and_eq {m1 m2 i : Nat} (hsub : (m1 &&& m2) = m1)
    (h1 : bitAtFast m1 i = true) : bitAtFast m2 i = true := by
  rw [bitAtFast_testBit] at h1 ⊢
  have h := congrArg (fun x => x.testBit i) hsub
  rw [Nat.testBit_and, h1, Bool.true_and] at h
  exact h

theorem bitAt_of_and_eq {m1 m2 i : Nat} (hsub : (m1 &&& m2) = m1)
    (h1 : bitAt m1 i = true) : bitAt m2 i = true := by
  rw [← bitAtFast_eq] at h1 ⊢
  exact bitAtFast_of_and_eq hsub h1

/-! ### `stripTwos`, `orbit15`, and `A` shift-based mask verification -/

def stripTwosAux : Nat → Nat → Nat → Nat × Nat
  | 0, v, n => (v, n)
  | fuel + 1, v, n => if n % 2 = 0 then stripTwosAux fuel (v + 1) (n >>> 1) else (v, n)

def stripTwos (n : Nat) : Nat × Nat := stripTwosAux 66 0 n

private theorem stripTwosAux_spec : ∀ fuel acc v u, v ≤ fuel → u % 2 = 1 →
    stripTwosAux fuel acc (2 ^ v * u) = (acc + v, u)
  | 0, acc, 0, u, _, hu => by simp [stripTwosAux]
  | fuel + 1, acc, 0, u, _, hu => by simp [stripTwosAux, hu]
  | fuel + 1, acc, v + 1, u, hle, hu => by
    have hev : (2 ^ (v + 1) * u) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (2 ^ v), show 2 % 2 = 0 from rfl]; simp
    have hsh : (2 ^ (v + 1) * u) >>> 1 = 2 ^ v * u := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.pow_succ, Nat.mul_assoc]
      have : 2 ^ v * (2 * u) = (2 ^ v * u) * 2 := by ac_rfl
      rw [this, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    simp only [stripTwosAux, hev, ↓reduceIte, hsh]
    rw [stripTwosAux_spec fuel (acc + 1) v u (by omega) hu]
    have : acc + 1 + v = acc + (v + 1) := by omega
    rw [this]

theorem stripTwos_spec {v u : Nat} (hv : v ≤ 66) (hu : u % 2 = 1) :
    stripTwos (2 ^ v * u) = (v, u) := by
  unfold stripTwos
  simpa using stripTwosAux_spec 66 0 v u hv hu

/-- The 5 orbits of multiplication by `2` on `ℤ / 15ℤ`. -/
def orbit15 (n : Nat) : Nat :=
  match n % 15 with
  | 0 => 0
  | 5 | 10 => 1
  | 3 | 6 | 9 | 12 => 2
  | 1 | 2 | 4 | 8 => 3
  | _ => 4

private theorem orbit15_mod15 (n : Nat) : orbit15 n = orbit15 (n % 15) := by
  simp [orbit15]

private theorem orbit15_mul_two_lt : ∀ r, r < 15 → orbit15 (2 * r) = orbit15 r := by
  intro r hr
  have : (List.range 15).all (fun k => decide (orbit15 (2 * k) = orbit15 k)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp this r (List.mem_range.mpr hr))

theorem orbit15_mul_two (n : Nat) : orbit15 (2 * n) = orbit15 n := by
  rw [orbit15_mod15 (2 * n), Nat.mul_mod, show 2 % 15 = 2 from rfl, ← orbit15_mod15,
    orbit15_mul_two_lt (n % 15) (Nat.mod_lt n (by decide)), ← orbit15_mod15]

theorem orbit15_pow_two_mul (v u : Nat) : orbit15 (2 ^ v * u) = orbit15 u := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, show 2 * u = u * 2 from Nat.mul_comm _ _, ← Nat.mul_assoc,
      show 2 ^ v * u * 2 = 2 * (2 ^ v * u) from Nat.mul_comm _ _, orbit15_mul_two, ih]

theorem orbit15_mod240 (n : Nat) : orbit15 (n % 240) = orbit15 n := by
  simp only [orbit15]
  rw [Nat.mod_mod_of_dvd n (by decide : 15 ∣ 240)]

/-- Exact `v ∈ [4, 64]` with `(2^v * ru) % 240 = ra` and parity `par` (`2` = any). -/
def shiftsFor (ru ra par : Nat) : List Nat :=
  (List.range' 4 61).filter fun v =>
    decide ((ru <<< v) % 240 = ra) && (decide (par = 2) || decide (v % 2 = par))

theorem mem_shiftsFor {u v ra par : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64)
    (hra : (2 ^ v * u) % 240 = ra) (hpar : par = 2 ∨ v % 2 = par) :
    v ∈ shiftsFor (u % 240) ra par := by
  unfold shiftsFor
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'.mpr ⟨v - 4, by omega, by omega⟩, ?_⟩
  have hsh : ((u % 240) <<< v) % 240 = ra := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_mod_mod, hra]
  have hp : (decide (par = 2) || decide (v % 2 = par)) = true := by
    cases hpar with
    | inl h => subst h; simp
    | inr h => simp [h]
  simp [hsh, hp]

/-- Verify `em`, `emRev`, and `em2` for all `(u, v)` with `u ∈ xs`, `v ∈ vs`, `lo ≤ u <<< v < hi`. -/
def shiftsInBandOK (M M2 em em2 emRev : Nat) (chkFwd chkRev : Bool) (lo hi : Nat)
    (vs xs : List Nat) : Bool :=
  xs.all fun u =>
    vs.all fun v =>
      let a := u <<< v
      if a < hi then
        if lo ≤ a then
          (if chkFwd then bitAtFast em (a % M) else true) &&
          (if chkRev then bitAtFast emRev (diffShift M a) else true) &&
          bitAtFast em2 (a % M2)
        else true
      else true

theorem shiftsInBandOK_sound {M M2 em em2 emRev lo hi : Nat} {chkFwd chkRev : Bool}
    {vs xs : List Nat}
    (h : shiftsInBandOK M M2 em em2 emRev chkFwd chkRev lo hi vs xs = true)
    {u v : Nat} (hu : u ∈ xs) (hv : v ∈ vs) (hlo : lo ≤ 2 ^ v * u) (hhi : 2 ^ v * u < hi) :
    (chkFwd = true → bitAtFast em ((2 ^ v * u) % M) = true) ∧
    (chkRev = true → bitAtFast emRev (diffShift M (2 ^ v * u)) = true) ∧
    bitAtFast em2 ((2 ^ v * u) % M2) = true := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h u hu) v hv
  have heq : u <<< v = 2 ^ v * u := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  dsimp only at h1
  simp only [heq, hhi, hlo, ↓reduceIte] at h1
  have h2 := (Bool.and_eq_true _ _).mp h1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  refine ⟨fun hf => by simpa [hf] using h3.1, fun hr => by simpa [hr] using h3.2, h2.2⟩

theorem shiftsInBandOK_of_chunks {M M2 em em2 emRev lo hi : Nat} {chkFwd chkRev : Bool}
    {vs xs : List Nat} (step : Nat) (hstep : 0 < step) (k : Nat) (hk : xs.length ≤ k * step)
    (h : ∀ i, i < k → shiftsInBandOK M M2 em em2 emRev chkFwd chkRev lo hi vs
      ((xs.drop (i * step)).take step) = true) :
    shiftsInBandOK M M2 em em2 emRev chkFwd chkRev lo hi vs xs = true :=
  all_of_chunks step hstep k hk h

/-- Even-`A` oracle with secondary prefilter `M2`, parity filter (`2` = any), and `stripTwos`. -/
def aOraclePar (M2 em2 par : Nat) (O : Nat → SearchTree) (n : Nat) : Bool :=
  bitAtFast em2 (n % M2) &&
    let p := stripTwos n
    (decide (par = 2) || decide (p.1 % 2 = par)) && (O (p.2 % 240)).has p.2

/-- Even-`A` oracle for `a_all` (checks `O_sq` or `O_ns`). -/
def aOracleAll (M2 em2 : Nat) (Osq Ons : Nat → SearchTree) (n : Nat) : Bool :=
  bitAtFast em2 (n % M2) &&
    let u := (stripTwos n).2
    (Osq (u % 240)).has u || (Ons (u % 240)).has u

theorem aOraclePar_sound {M2 em2 par v u : Nat} {O : Nat → SearchTree}
    (hv : v ≤ 66) (hu : u % 2 = 1) (hpar : par = 2 ∨ v % 2 = par)
    (hbit : bitAtFast em2 ((2 ^ v * u) % M2) = true) (hhas : (O (u % 240)).has u = true) :
    aOraclePar M2 em2 par O (2 ^ v * u) = true := by
  unfold aOraclePar
  rw [stripTwos_spec hv hu]
  cases hpar with
  | inl h => subst h; simp [hbit, hhas]
  | inr h => simp [hbit, hhas, h]

theorem aOracleAll_sound {M2 em2 v u : Nat} {Osq Ons : Nat → SearchTree}
    (hv : v ≤ 66) (hu : u % 2 = 1)
    (hbit : bitAtFast em2 ((2 ^ v * u) % M2) = true)
    (hhas : (Osq (u % 240)).has u = true ∨ (Ons (u % 240)).has u = true) :
    aOracleAll M2 em2 Osq Ons (2 ^ v * u) = true := by
  unfold aOracleAll
  rw [stripTwos_spec hv hu]
  rcases hhas with h | h <;> simp [hbit, h]

/-! ### `C` family coverage (split into 3 bands + `C_sq_roots`) -/

def bandOfC (c : Nat) : Nat :=
  if c < sieveOddB55 then 0 else if c < sieveOddB62 then 1 else 2

/-- Slice check for a non-square odd-`c` family into 3-band `SearchTree`s `C bd r240`. -/
def oddFamilyNSSliceOK (C : Nat → Nat → SearchTree) (y z w u t xlo xhi st len : Nat) : Bool :=
  let base := y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9
  let g := y * z * w * u * t
  (List.range' st len).all fun i =>
    let x := xlo + 2 * i
    if decide (x ≤ xhi) && sieveSqfree271 x && decide (x.gcd g = 1) then
      let c := base * x ^ 4
      (C (bandOfC c) (c % 240)).has c
    else true

theorem oddFamilyNSSliceOK_complete {C : Nat → Nat → SearchTree}
    {y z w u t xlo xhi st len x : Nat}
    (hok : oddFamilyNSSliceOK C y z w u t xlo xhi st len = true)
    (hxlo_odd : xlo % 2 = 1) (hxlo : xlo ≤ x) (hxhi : x ≤ xhi)
    (hx_odd : x % 2 = 1) (hsf : sieveSqfree271 x = true) (hg : x.gcd (y * z * w * u * t) = 1)
    (hst : st ≤ (x - xlo) / 2) (hlen : (x - xlo) / 2 < st + len) :
    let c := x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9
    (C (bandOfC c) (c % 240)).has c = true := by
  unfold oddFamilyNSSliceOK at hok
  have hi : (x - xlo) / 2 ∈ List.range' st len :=
    List.mem_range'.mpr ⟨(x - xlo) / 2 - st, by omega, by omega⟩
  have h1 := List.all_eq_true.mp hok _ hi
  have hx_eq : xlo + 2 * ((x - xlo) / 2) = x := by omega
  dsimp only at h1
  rw [hx_eq] at h1
  simp only [decide_eq_true hxhi, hsf, decide_eq_true hg, Bool.and_self, ↓reduceIte] at h1
  have heq : x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9 =
      y ^ 5 * z ^ 6 * w ^ 7 * u ^ 8 * t ^ 9 * x ^ 4 := by ac_rfl
  dsimp only
  rwa [heq]

/-- Slice check for a square odd-`c` family (`y = w = t = 1`), checking `C` and `C_roots`. -/
def oddFamilySqSliceOK (C : Nat → Nat → SearchTree) (R : SearchTree)
    (z u xlo xhi st len : Nat) : Bool :=
  let rbase := z ^ 3 * u ^ 4
  let g := z * u
  (List.range' st len).all fun i =>
    let x := xlo + 2 * i
    if decide (x ≤ xhi) && sieveSqfree271 x && decide (x.gcd g = 1) then
      let X := x * x * rbase
      let c := X * X
      (C (bandOfC c) (c % 240)).has c && R.has X
    else true

theorem oddFamilySqSliceOK_complete {C : Nat → Nat → SearchTree} {R : SearchTree}
    {z u xlo xhi st len x : Nat}
    (hok : oddFamilySqSliceOK C R z u xlo xhi st len = true)
    (hxlo_odd : xlo % 2 = 1) (hxlo : xlo ≤ x) (hxhi : x ≤ xhi)
    (hx_odd : x % 2 = 1) (hsf : sieveSqfree271 x = true)
    (hg : x.gcd (1 * z * 1 * u * 1) = 1)
    (hst : st ≤ (x - xlo) / 2) (hlen : (x - xlo) / 2 < st + len) :
    let X := x ^ 2 * z ^ 3 * u ^ 4
    let c := x ^ 4 * 1 ^ 5 * z ^ 6 * 1 ^ 7 * u ^ 8 * 1 ^ 9
    (C (bandOfC c) (c % 240)).has c = true ∧ R.has X = true := by
  unfold oddFamilySqSliceOK at hok
  have hi : (x - xlo) / 2 ∈ List.range' st len :=
    List.mem_range'.mpr ⟨(x - xlo) / 2 - st, by omega, by omega⟩
  have h1 := List.all_eq_true.mp hok _ hi
  have hx_eq : xlo + 2 * ((x - xlo) / 2) = x := by omega
  have hg' : x.gcd (z * u) = 1 := by simpa [Nat.one_mul, Nat.mul_one] using hg
  dsimp only at h1
  rw [hx_eq] at h1
  simp only [decide_eq_true hxhi, hsf, decide_eq_true hg', Bool.and_self, ↓reduceIte] at h1
  have hX : x * x * (z ^ 3 * u ^ 4) = x ^ 2 * z ^ 3 * u ^ 4 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hC : (x * x * (z ^ 3 * u ^ 4)) * (x * x * (z ^ 3 * u ^ 4)) =
      x ^ 4 * 1 ^ 5 * z ^ 6 * 1 ^ 7 * u ^ 8 * 1 ^ 9 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; ac_rfl
  rw [hC, hX] at h1
  exact (Bool.and_eq_true _ _).mp h1

/-! ### `O_sq` (`s = u^2 * v^3 ≤ XMAX`), `O_ns` (`¬(y=1∧w=1)`), and `U_small` coverage -/

/-- Slice check for odd `u^2 * v^3 ≤ XMAX` at fixed `v`. -/
def sqRootSliceAt (O : Nat → SearchTree) (L v uSt uLen : Nat) : Bool :=
  let v3 := v ^ 3
  (List.range' uSt uLen).all fun i =>
    let u := 2 * i + 1
    let s := u * u * v3
    if s ≤ L then
      let n := s * s
      (O (n % 240)).has n
    else true

theorem sqRootSliceAt_complete {O : Nat → SearchTree} {L v uSt uLen u : Nat}
    (h : sqRootSliceAt O L v uSt uLen = true) (huo : u % 2 = 1)
    (hst : uSt ≤ u / 2) (hlen : u / 2 < uSt + uLen) (hle : u ^ 2 * v ^ 3 ≤ L) :
    let n := (u ^ 2 * v ^ 3) ^ 2
    (O (n % 240)).has n = true := by
  unfold sqRootSliceAt at h
  have hi : u / 2 ∈ List.range' uSt uLen :=
    List.mem_range'.mpr ⟨u / 2 - uSt, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h _ hi
  dsimp only at h1
  have hu_eq : 2 * (u / 2) + 1 = u := by omega
  have hu2 : u * u = u ^ 2 := by simp [Nat.pow_succ]
  have hs2 : (u ^ 2 * v ^ 3) * (u ^ 2 * v ^ 3) = (u ^ 2 * v ^ 3) ^ 2 := by simp [Nat.pow_succ]
  simp only [hu_eq, hu2, hle, ↓reduceIte, hs2] at h1
  exact h1

/-- Extend odd square-root `v^3 * u^2 ≤ L` starting from `u = 1`. -/
def extendSqU (O : Nat → SearchTree) (L v3 : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, u =>
    let s := u * u * v3
    if s ≤ L then (O ((s * s) % 240)).has (s * s) && extendSqU O L v3 fuel (u + 2)
    else true

theorem extendSqU_complete {O : Nat → SearchTree} {L v3 fuel b u : Nat}
    (h : extendSqU O L v3 fuel b = true)
    (hb : b ≤ u) (hbo : b % 2 = 1) (huo : u % 2 = 1) (hfu : u < b + 2 * fuel)
    (hle : u * u * v3 ≤ L) :
    (O (((u * u * v3) * (u * u * v3)) % 240)).has ((u * u * v3) * (u * u * v3)) = true := by
  induction fuel generalizing b with
  | zero => omega
  | succ fuel ih =>
    have hmono : b * b * v3 ≤ u * u * v3 :=
      Nat.mul_le_mul_right v3 (Nat.mul_le_mul hb hb)
    have hle' : b * b * v3 ≤ L := Nat.le_trans hmono hle
    simp only [extendSqU, hle', ↓reduceIte, Bool.and_eq_true] at h
    by_cases he : u = b
    · subst he; exact h.1
    · exact ih h.2 (by omega) (by omega) (by omega)

private theorem odd_of_mul_odd_l {a b : Nat} (h : (a * b) % 2 = 1) : a % 2 = 1 := by
  cases Nat.mod_two_eq_zero_or_one a with
  | inl h0 =>
    have : (a * b) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  | inr h1 => exact h1

private theorem odd_of_pow_odd' {a k : Nat} (hk : 0 < k) (h : (a ^ k) % 2 = 1) : a % 2 = 1 := by
  cases Nat.mod_two_eq_zero_or_one a with
  | inl h0 =>
    cases k with
    | zero => omega
    | succ m =>
      have : (a ^ (m + 1)) % 2 = 0 := by rw [Nat.pow_succ, Nat.mul_mod, h0]; simp
      omega
  | inr h1 => exact h1

/-- Odd-only base extension stepping by `+2` from odd `b`. -/
def extendOddAt (L p k : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, b => if p * b ^ k < L then p * b ^ k :: extendOddAt L p k fuel (b + 2) else []

theorem extendOddAt_complete {L p k fuel b x : Nat}
    (hb : b ≤ x) (hbo : b % 2 = 1) (hxo : x % 2 = 1) (hx : x < b + 2 * fuel)
    (hlt : p * x ^ k < L) : p * x ^ k ∈ extendOddAt L p k fuel b := by
  induction fuel generalizing b with
  | zero => omega
  | succ fuel ih =>
    have hmono := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hb k)
    have hlt' : p * b ^ k < L := Nat.lt_of_le_of_lt hmono hlt
    simp only [extendOddAt, hlt', ↓reduceIte, List.mem_cons]
    by_cases he : x = b
    · exact Or.inl (by simp [he])
    · exact Or.inr (ih (by omega) (by omega) (by omega))

def extendOddFast (L B k : Nat) (ps : List Nat) : List Nat :=
  ps.flatMap fun p => extendOddAt L p k (B / 2 + 1) 1

theorem extendOddFast_complete {L B k p b : Nat} {ps : List Nat}
    (hp : p ∈ ps) (hb : b ≤ B) (hbo : b % 2 = 1) (hlt : p * b ^ k < L) :
    p * b ^ k ∈ extendOddFast L B k ps :=
  List.mem_flatMap.mpr ⟨p, hp, extendOddAt_complete (by omega) (by decide) hbo (by omega) hlt⟩

def fastOddAt (L B5 B6 B7 x : Nat) : List Nat :=
  if x % 2 = 0 then []
  else extendOddFast L B7 7 (extendOddFast L B6 6 (extendOddFast L B5 5 [x ^ 4]))

theorem fast_cover_odd_sq {O : Nat → SearchTree} {L B2 B3 : Nat}
    (h3 : L < (B3 + 1) ^ 3)
    (hv1 : ∀ u, u % 2 = 1 → u ^ 2 ≤ L → (O (((u ^ 2) ^ 2) % 240)).has ((u ^ 2) ^ 2) = true)
    (hv3 : ∀ v, 3 ≤ v → v ≤ B3 → v % 2 = 1 →
      extendSqU O L (v ^ 3) (B2 / 2 + 1) 1 = true)
    (h2 : L < (B2 + 1) ^ 2)
    {s : Nat} (_hs : 0 < s) (hso : s % 2 = 1) (hle : s ≤ L)
    (u v : Nat) (hu : 0 < u) (hv : 0 < v) (heq : s = u ^ 2 * v ^ 3) :
    (O ((s ^ 2) % 240)).has (s ^ 2) = true := by
  subst heq
  have hu2p : 0 < u ^ 2 := Nat.pow_pos hu
  have hv3p : 0 < v ^ 3 := Nat.pow_pos hv
  have huo : u % 2 = 1 := odd_of_pow_odd' (by decide : 0 < 2) (odd_of_mul_odd_l hso)
  have hvo : v % 2 = 1 := odd_of_pow_odd' (by decide : 0 < 3) (odd_of_mul_odd_l (by rw [Nat.mul_comm]; exact hso))
  have hvle : v ≤ B3 := by
    have hlt3 : v ^ 3 < (B3 + 1) ^ 3 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (by simpa using Nat.mul_le_mul_right (v ^ 3) hu2p) hle) h3
    by_cases h : v ≤ B3
    · exact h
    · exact absurd (Nat.pow_le_pow_left (show B3 + 1 ≤ v by omega) 3) (Nat.not_le_of_gt hlt3)
  have hule : u ≤ B2 := by
    have hlt2 : u ^ 2 < (B2 + 1) ^ 2 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ hv3p) hle) h2
    by_cases h : u ≤ B2
    · exact h
    · exact absurd (Nat.pow_le_pow_left (show B2 + 1 ≤ u by omega) 2) (Nat.not_le_of_gt hlt2)
  by_cases hv1c : v = 1
  · subst hv1c; simpa using hv1 u huo (by simpa using hle)
  · have hres := extendSqU_complete (hv3 v (by omega) hvle hvo) (by omega) (by decide) huo
      (by omega) (by simpa [Nat.pow_succ] using hle)
    simpa [Nat.pow_succ] using hres

/-- Non-square odd product enumeration (skips `y = 1 ∧ w = 1`). -/
def extendOddW (L B7 : Nat) (skipOne : Bool) (ps : List Nat) : List Nat :=
  ps.flatMap fun p => extendOddAt L p 7 (B7 / 2 + 1) (if skipOne then 3 else 1)

def fastOddNS_XY (L B6 B7 x y : Nat) : List Nat :=
  if x % 2 = 0 ∨ y % 2 = 0 ∨ L ≤ x ^ 4 * y ^ 5 then []
  else extendOddW L B7 (decide (y = 1)) (extendOddFast L B6 6 [x ^ 4 * y ^ 5])

def fastOddNS_At (L B5 B6 B7 x : Nat) : List Nat :=
  if x % 2 = 0 then []
  else
    extendOddW L B7 true (extendOddFast L B6 6 [x ^ 4]) ++
    extendOddFast L B7 7 (extendOddFast L B6 6 (extendOddAt L (x ^ 4) 5 (B5 / 2 + 1) 3))

theorem fast_cover_odd_ns {O : Nat → SearchTree} {L B4 B5 B6 B7 T : Nat}
    (h4 : L ≤ (B4 + 1) ^ 4) (h5 : L ≤ (B5 + 1) ^ 5)
    (h6 : L ≤ (B6 + 1) ^ 6) (h7 : L ≤ (B7 + 1) ^ 7)
    (hsmall : ∀ x, x < T → x ≤ B4 → x % 2 = 1 → ∀ y, y ≤ B5 → y % 2 = 1 →
      (fastOddNS_XY L B6 B7 x y).all (fun n => (O (n % 240)).has n) = true)
    (hlarge : ∀ x, T ≤ x → x ≤ B4 → x % 2 = 1 →
      (fastOddNS_At L B5 B6 B7 x).all (fun n => (O (n % 240)).has n) = true) :
    ∀ n, ProductRep n → n % 2 = 1 → n < L → (¬ ∃ s, n = s ^ 2) →
      (O (n % 240)).has n = true := by
  intro n h hodd hlt hns
  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := h
  have hyw : y ≠ 1 ∨ w ≠ 1 := by
    by_cases hy1 : y = 1
    · by_cases hw1 : w = 1
      · exfalso
        refine hns ⟨x ^ 2 * z ^ 3, ?_⟩
        subst hy1; subst hw1
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]; ac_rfl
      · exact Or.inr hw1
    · exact Or.inl hy1
  have hwo := odd_of_pow_odd' (by decide : 0 < 7) (odd_of_mul_odd_l (by rw [Nat.mul_comm]; exact hodd))
  have h123 := odd_of_mul_odd_l hodd
  have hzo := odd_of_pow_odd' (by decide : 0 < 6) (odd_of_mul_odd_l (by rw [Nat.mul_comm]; exact h123))
  have h12 := odd_of_mul_odd_l h123
  have hyo := odd_of_pow_odd' (by decide : 0 < 5) (odd_of_mul_odd_l (by rw [Nat.mul_comm]; exact h12))
  have hxo := odd_of_pow_odd' (by decide : 0 < 4) (odd_of_mul_odd_l h12)
  have hx4 := Nat.pow_pos (n := 4) hx
  have hy5 := Nat.pow_pos (n := 5) hy
  have hz6 := Nat.pow_pos (n := 6) hz
  have hw7 := Nat.pow_pos (n := 7) hw
  have hp2 := Nat.mul_pos hx4 hy5
  have hp3 := Nat.mul_pos hp2 hz6
  have hlt3 : x ^ 4 * y ^ 5 * z ^ 6 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw7) hlt
  have hlt2 : x ^ 4 * y ^ 5 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hz6) hlt3
  have hlt1 : x ^ 4 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hy5) hlt2
  have hb4 := base_bound (p := 1) (by decide) h4 (by simpa using hlt1)
  have hb5 := base_bound hx4 h5 hlt2
  have hb6 := base_bound hp2 h6 hlt3
  have hb7 := base_bound hp3 h7 hlt
  by_cases ht : x < T
  · have hmem : x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 ∈ fastOddNS_XY L B6 B7 x y := by
      unfold fastOddNS_XY extendOddW
      have hnc : ¬ (x % 2 = 0 ∨ y % 2 = 0 ∨ L ≤ x ^ 4 * y ^ 5) := by omega
      simp only [hnc, ↓reduceIte]
      apply List.mem_flatMap.mpr
      refine ⟨x ^ 4 * y ^ 5 * z ^ 6,
        extendOddFast_complete (List.mem_singleton_self _) hb6 hzo hlt3, ?_⟩
      by_cases hy1 : y = 1
      · simp only [hy1, decide_true, ↓reduceIte]
        have hw3 : 3 ≤ w := by omega
        exact extendOddAt_complete hw3 (by decide) hwo (by omega) (by simpa [hy1] using hlt)
      · simp only [decide_eq_false hy1, Bool.false_eq_true, ↓reduceIte]
        exact extendOddAt_complete (by omega) (by decide) hwo (by omega) hlt
    exact List.all_eq_true.mp (hsmall x ht hb4 hxo y hb5 hyo) _ hmem
  · have hmem : x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 ∈ fastOddNS_At L B5 B6 B7 x := by
      unfold fastOddNS_At extendOddW
      have hnc : ¬ (x % 2 = 0) := by omega
      simp only [hnc, ↓reduceIte]
      apply List.mem_append.mpr
      by_cases hy1 : y = 1
      · left
        have hw3 : 3 ≤ w := by omega
        apply List.mem_flatMap.mpr
        refine ⟨x ^ 4 * z ^ 6,
          extendOddFast_complete (List.mem_singleton_self _) hb6 hzo (by simpa [hy1] using hlt3), ?_⟩
        simpa [hy1] using extendOddAt_complete hw3 (by decide) hwo (by omega) (by simpa [hy1] using hlt)
      · right
        have hy3 : 3 ≤ y := by omega
        exact extendOddFast_complete
          (extendOddFast_complete
            (extendOddAt_complete hy3 (by decide) hyo (by omega) hlt2)
            hb6 hzo hlt3)
          hb7 hwo hlt
    exact List.all_eq_true.mp (hlarge x (by omega) hb4 hxo) _ hmem

/-- Single-tree odd product coverage (for `U_small` and `U_small2`). -/
theorem fast_cover_odd_tree {T : SearchTree} {L B4 B5 B6 B7 : Nat}
    (h4 : L ≤ (B4 + 1) ^ 4) (h5 : L ≤ (B5 + 1) ^ 5)
    (h6 : L ≤ (B6 + 1) ^ 6) (h7 : L ≤ (B7 + 1) ^ 7)
    (hcov : (List.range' 0 (B4 / 2 + 1)).all (fun i =>
      (fastOddAt L B5 B6 B7 (2 * i + 1)).all T.has) = true) :
    ∀ n, ProductRep n → n % 2 = 1 → n < L → T.has n = true := by
  intro n h hodd hlt
  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := h
  have hwo := odd_of_pow_odd' (by decide : 0 < 7) (odd_of_mul_odd_l (by rw [Nat.mul_comm]; exact hodd))
  have h123 := odd_of_mul_odd_l hodd
  have hzo := odd_of_pow_odd' (by decide : 0 < 6) (odd_of_mul_odd_l (by rw [Nat.mul_comm]; exact h123))
  have h12 := odd_of_mul_odd_l h123
  have hyo := odd_of_pow_odd' (by decide : 0 < 5) (odd_of_mul_odd_l (by rw [Nat.mul_comm]; exact h12))
  have hxo := odd_of_pow_odd' (by decide : 0 < 4) (odd_of_mul_odd_l h12)
  have hx4 := Nat.pow_pos (n := 4) hx
  have hy5 := Nat.pow_pos (n := 5) hy
  have hz6 := Nat.pow_pos (n := 6) hz
  have hw7 := Nat.pow_pos (n := 7) hw
  have hp2 := Nat.mul_pos hx4 hy5
  have hp3 := Nat.mul_pos hp2 hz6
  have hlt3 : x ^ 4 * y ^ 5 * z ^ 6 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw7) hlt
  have hlt2 : x ^ 4 * y ^ 5 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hz6) hlt3
  have hlt1 : x ^ 4 < L := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hy5) hlt2
  have hb4 := base_bound (p := 1) (by decide) h4 (by simpa using hlt1)
  have hb5 := base_bound hx4 h5 hlt2
  have hb6 := base_bound hp2 h6 hlt3
  have hb7 := base_bound hp3 h7 hlt
  have hmem : x ^ 4 * y ^ 5 * z ^ 6 * w ^ 7 ∈ fastOddAt L B5 B6 B7 x := by
    unfold fastOddAt
    have hnc : ¬ (x % 2 = 0) := by omega
    simp only [hnc, ↓reduceIte]
    exact extendOddFast_complete
      (extendOddFast_complete
        (extendOddFast_complete (List.mem_singleton_self _) hb5 hyo hlt2) hb6 hzo hlt3) hb7 hwo hlt
  have hi : x / 2 ∈ List.range' 0 (B4 / 2 + 1) := List.mem_range'.mpr ⟨x / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp hcov _ hi
  rw [show 2 * (x / 2) + 1 = x by omega] at h1
  exact List.all_eq_true.mp h1 _ hmem

/-! ### Band split, subgroup witness coverage, and Case 1 even-factor coverage -/

/-- Verify `xs ⊆ B` for elements in `[lo, hi)`. -/
def bandSplitOK (lo hi : Nat) (B : SearchTree) (xs : List Nat) : Bool :=
  xs.all fun n => if lo ≤ n then if n < hi then B.has n else true else true

theorem bandSplitOK_sound {lo hi n : Nat} {B : SearchTree} {xs : List Nat}
    (h : bandSplitOK lo hi B xs = true) (hn : n ∈ xs) (hlo : lo ≤ n) (hhi : n < hi) :
    n ∈ B.values := by
  have h1 := List.all_eq_true.mp h n hn
  simp only [hlo, hhi, ↓reduceIte] at h1
  exact SearchTree.has_sound B n h1

/-- Certify subgroup filtering using fast small bad divisors plus a fallback `KeyTree`. -/
def coverSubgroup (isGood : Nat → Bool) (badSmall : List Nat) (badTree : KeyTree)
    (T : SearchTree) (xs : List Nat) : Bool :=
  xs.all fun n =>
    T.has n ||
    badSmall.any (fun p => decide (n % p = 0)) ||
    (let d := badTree.get n; decide (0 < d ∧ n % d = 0) && !isGood d)

theorem coverSubgroup_sound {isGood : Nat → Bool} {badSmall : List Nat}
    {badTree : KeyTree} {T : SearchTree} {xs : List Nat}
    (hsm : badSmall.all (fun p => decide (0 < p) && !isGood p) = true)
    (h : coverSubgroup isGood badSmall badTree T xs = true)
    {n : Nat} (hn : n ∈ xs) (hall : ∀ d, d ∣ n → isGood d = true) :
    n ∈ T.values := by
  have h1 := List.all_eq_true.mp h n hn
  dsimp only at h1
  rcases Bool.or_eq_true _ _ |>.mp h1 with h12 | h3
  · rcases Bool.or_eq_true _ _ |>.mp h12 with ht | hp
    · exact SearchTree.has_sound T n ht
    · obtain ⟨p, hpm, hpd⟩ := List.any_eq_true.mp hp
      have hbad := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hsm p hpm)
      have hg := hall p (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpd))
      rw [hg] at hbad; exact absurd hbad.2 (by decide)
  · have h3' := (Bool.and_eq_true _ _).mp h3
    obtain ⟨_, hnd⟩ := of_decide_eq_true h3'.1
    have hg := hall (badTree.get n) (Nat.dvd_of_mod_eq_zero hnd)
    rw [hg] at h3'; exact absurd h3'.2 (by decide)

/-- Certify Case 1 even factors `2^k * w ≤ L` (`2 ≤ k ≤ 32`) from `U_small`. -/
def coverCase1Even (L : Nat) (E1 : SearchTree) (us : List Nat) : Bool :=
  us.all fun w =>
    (List.range' 2 32).all fun k =>
      let e := w <<< k
      if e ≤ L then E1.has e else true

theorem coverCase1Even_sound {L w k : Nat} {E1 : SearchTree} {us : List Nat}
    (h : coverCase1Even L E1 us = true) (hw : w ∈ us) (hk2 : 2 ≤ k) (hk33 : k ≤ 33)
    (hle : 2 ^ k * w ≤ L) : 2 ^ k * w ∈ E1.values := by
  have h1 := List.all_eq_true.mp h w hw
  have hkm : k ∈ List.range' 2 32 := List.mem_range'.mpr ⟨k - 2, by omega, by omega⟩
  have h2 := List.all_eq_true.mp h1 k hkm
  have heq : w <<< k = 2 ^ k * w := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  dsimp only at h2
  simp only [heq, hle, ↓reduceIte] at h2
  exact SearchTree.has_sound E1 _ h2

/-! ### Coprimality helper for `3` and `5` mod `240` -/

theorem dvd3_mod240_not_coprime {a b : Nat} (ha : a % 240 % 3 = 0) (hb : b % 240 % 3 = 0) :
    a.gcd b ≠ 1 := by
  intro hg
  have ha' : 3 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hb' : 3 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have h := Nat.dvd_gcd ha' hb'
  rw [hg] at h; exact (by decide : ¬ 3 ∣ 1) h

theorem dvd5_mod240_not_coprime {a b : Nat} (ha : a % 240 % 5 = 0) (hb : b % 240 % 5 = 0) :
    a.gcd b ≠ 1 := by
  intro hg
  have ha' : 5 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hb' : 5 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have h := Nat.dvd_gcd ha' hb'
  rw [hg] at h; exact (by decide : ¬ 5 ∣ 1) h

/-- Unified Case 1 exclusion via `sumCertListSkip5` chunks. -/
theorem case1_no_sum_of_chunks {M em bm : Nat} {E : Nat → Bool} {K : KeyListTree}
    {us es : List Nat} (hM : 0 < M) (he_ok : bucketOKList M bm K es = true)
    (chunks : List (List (Nat × List Nat)))
    (hch : ∀ ch ∈ chunks, allSumCertsListSkip5 M em bm E K ch = true)
    (heq : us = chunks.flatMap (List.map Prod.fst))
    {u e : Nat} (hu : u ∈ us) (he : e ∈ es)
    (hX : maskedEven M em E (u + e) = true) (hcop : u.gcd e = 1) :
    absDiff u e % 5 = 0 ∧ absDiff u e % 25 ≠ 0 := by
  rw [heq] at hu
  obtain ⟨ch, hchm, hum⟩ := List.mem_flatMap.mp hu
  exact allSumCertsListSkip5_sound hM he_ok (hch ch hchm) hum he hX hcop

/-- Unified Case 2 exclusion via `sumCertList` chunks. -/
theorem case2_no_sum_of_chunks {M em bm : Nat} {E : Nat → Bool} {K : KeyListTree}
    {ps qs : List Nat} (hM : 0 < M) (hq_ok : bucketOKList M bm K qs = true)
    (chunks : List (List (Nat × List Nat)))
    (hch : ∀ ch ∈ chunks, allSumCertsList M em bm E K ch = true)
    (heq : ps = chunks.flatMap (List.map Prod.fst))
    {p q : Nat} (hp : p ∈ ps) (hq : q ∈ qs)
    (hX : maskedEven M em E (p + q) = true) : p.gcd q ≠ 1 := by
  rw [heq] at hp
  obtain ⟨ch, hchm, hpm⟩ := List.mem_flatMap.mp hp
  exact allSumCertsList_sound hM hq_ok (hch ch hchm) hpm hq hX

/-- Double-root oracle for Case 2: checks `s = 2 * X` with `X ∈ R`. -/
def dblRootOracle (R : SearchTree) (s : Nat) : Bool :=
  decide (s % 2 = 0) && R.has (s >>> 1)

theorem dblRootOracle_sound {R : SearchTree} {X : Nat} (h : R.has X = true) :
    dblRootOracle R (2 * X) = true := by
  unfold dblRootOracle
  have hsh : (2 * X) >>> 1 = X := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
  simp [hsh, h]

/-- `SearchTree.has` → `maskedEven` when `evenMaskOK` holds for a single mask `M`. -/
def singleMaskOK (M em : Nat) (xs : List Nat) : Bool :=
  xs.all fun n => bitAtFast em (n % M)

theorem singleMaskOK_of_chunks {M em : Nat} {xs : List Nat}
    (step : Nat) (hstep : 0 < step) (k : Nat) (hk : xs.length ≤ k * step)
    (h : ∀ i, i < k → singleMaskOK M em ((xs.drop (i * step)).take step) = true) :
    singleMaskOK M em xs = true :=
  all_of_chunks step hstep k hk h

theorem mem_to_masked_single {M em n : Nat} {E : Nat → Bool} {t : SearchTree}
    (hok : singleMaskOK M em t.values = true) (hhas : t.has n = true) (hE : E n = true) :
    maskedEven M em E n = true := by
  have hb := List.all_eq_true.mp hok n (SearchTree.has_sound t n hhas)
  simp only [maskedEven, (bitAtFast_eq em (n % M)) ▸ hb, hE, Bool.and_self]

/-- Double-mask check for Case 2 (`2 * X` for `X ∈ R.values`). -/
def dblMaskOK (M em : Nat) (xs : List Nat) : Bool :=
  xs.all fun x => bitAtFast em ((2 * x) % M)

theorem dblMaskOK_of_chunks {M em : Nat} {xs : List Nat}
    (step : Nat) (hstep : 0 < step) (k : Nat) (hk : xs.length ≤ k * step)
    (h : ∀ i, i < k → dblMaskOK M em ((xs.drop (i * step)).take step) = true) :
    dblMaskOK M em xs = true :=
  all_of_chunks step hstep k hk h

theorem dbl_mem_to_masked {M em X : Nat} {t : SearchTree}
    (hok : dblMaskOK M em t.values = true) (hhas : t.has X = true) :
    maskedEven M em (dblRootOracle t) (2 * X) = true := by
  have hb := List.all_eq_true.mp hok X (SearchTree.has_sound t X hhas)
  simp only [maskedEven, (bitAtFast_eq em ((2 * X) % M)) ▸ hb, dblRootOracle_sound hhas, Bool.and_self]

/-- Master 3-band / 6-bucket / mod-240 exclusion lemma.
`bd ∈ {0, 1, 2}`, `rb, rc < 240`, `rb % 2 = 1`, `rc % 2 = 1`, `rb % 16 = rc % 16`,
`¬ (rb % 3 = 0 ∧ rc % 3 = 0)`, `¬ (rb % 5 = 0 ∧ rc % 5 = 0)`. -/
theorem mod240_no_coprime_sum {P : Nat → Nat → Prop} {B C : Nat → List Nat}
    (hpair : ∀ rb rc, rb < 240 → rc < 240 → rb % 2 = 1 → rc % 2 = 1 →
      rb % 16 = rc % 16 → ¬ (rb % 3 = 0 ∧ rc % 3 = 0) → ¬ (rb % 5 = 0 ∧ rc % 5 = 0) →
      NoCoprimeDiff (P ((rc + 240 - rb) % 240)) (B rb) (C rc))
    {a b c : Nat} (ha0 : 0 < a) (he : a + b = c) (hg : a.gcd b = 1)
    (ha16 : a % 16 = 0) (hbo : b % 2 = 1) (hco : c % 2 = 1)
    (hP : P (a % 240) a) (hb : b ∈ B (b % 240)) (hc : c ∈ C (c % 240)) : False := by
  have hgc : b.gcd c = 1 := by rw [← he, Nat.gcd_add_self_right, Nat.gcd_comm]; exact hg
  have hn3 : ¬ (b % 240 % 3 = 0 ∧ c % 240 % 3 = 0) :=
    fun h3 => dvd3_mod240_not_coprime h3.1 h3.2 hgc
  have hn5 : ¬ (b % 240 % 5 = 0 ∧ c % 240 % 5 = 0) :=
    fun h5 => dvd5_mod240_not_coprime h5.1 h5.2 hgc
  have hmod16 : b % 240 % 16 = c % 240 % 16 := by omega
  have hra : (c % 240 + 240 - b % 240) % 240 = a % 240 := by omega
  have hnc := hpair (b % 240) (c % 240) (by omega) (by omega) (by omega) (by omega) hmod16 hn3 hn5
  rw [hra] at hnc
  have hsub : c - b = a := by omega
  exact hnc b hb c hc (by omega) (hsub.symm ▸ hP) hgc

end JSP000780.Finite
