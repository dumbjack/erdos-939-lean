module
public import Erdos939.Residue

@[expose] public section
namespace JSP000780.Finite

/-- Kernel arithmetic implementation of a single bit test. -/
def bitAt (m i : Nat) : Bool := decide (m / 2^i % 2 = 1)

theorem bitAt_eq (m i : Nat) : bitAt m i = m.testBit i := by
  exact Nat.testBit_eq_decide_div_mod_eq.symm

def rotateR (M m k : Nat) : Nat := (m >>> k) ||| (m <<< (M-k))

theorem rotateR_sound {M m k j : Nat} (hk : k < M) (hj : j < M)
    (h : m.testBit ((j+k)%M) = true) : (rotateR M m k).testBit j = true := by
  unfold rotateR
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases hlt : j+k < M
  · have he : (j+k)%M = k+j := by rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]
    rw [he] at h
    simp [h]
  · have hh : M ≤ j+k := by omega
    have hsub : (j+k)%M = j-(M-k) := by
      rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (by omega)]
      omega
    have hj' : j ≥ M-k := by omega
    rw [hsub] at h
    simp [hj', h]

/-- Bitset encoding of a finite set of residues. -/
def maskOf (xs : List Nat) : Nat := xs.foldr (fun x m => 2^x ||| m) 0

theorem maskOf_sound (xs : List Nat) (i : Nat) (h : (maskOf xs).testBit i = true) : i ∈ xs := by
  induction xs with
  | nil => simp [maskOf] at h
  | cons x xs ih =>
    simp only [maskOf, List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h
    rcases h with hx | hx
    · exact List.mem_cons.mpr (Or.inl (of_decide_eq_true hx).symm)
    · exact List.mem_cons.mpr (Or.inr (ih hx))

/-- A mapping from residue keys to their original odd candidate. -/
inductive KeyTree where
  | empty
  | node (key value : Nat) (left right : KeyTree)

def KeyTree.get (t : KeyTree) (n : Nat) : Nat :=
  match t with
  | .empty => 0
  | .node k v l r => if n = k then v else if n < k then l.get n else r.get n

/-- An odd bucket is certified by testing its mask and unique residue lookup. -/
def bucketOK (M mask : Nat) (K : KeyTree) (xs : List Nat) : Bool :=
  xs.all fun n => bitAt mask (n%M) && decide (K.get (n%M) = n)

theorem bucketOK_sound {M mask : Nat} {K : KeyTree} {xs : List Nat}
    (h : bucketOK M mask K xs = true) {n : Nat} (hn : n ∈ xs) :
    mask.testBit (n%M) = true ∧ K.get (n%M) = n := by
  have h' := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h n hn)
  exact ⟨(bitAt_eq _ _).symm ▸ h'.1, of_decide_eq_true h'.2⟩

/-- The intersection of the residue masks is exactly the supplied shortlist.
No trust in the code which produces the shortlist is needed. -/
def shortlistOK (M em bm k : Nat) (js : List Nat) : Bool :=
  decide (bm &&& rotateR M em k = maskOf js)

theorem shortlist_sound {M em bm k j : Nat} {js : List Nat}
    (hk : k < M) (hj : j < M) (hb : bm.testBit j = true)
    (he : em.testBit ((j+k)%M) = true) (h : shortlistOK M em bm k js = true) : j ∈ js := by
  have hh : bm &&& rotateR M em k = maskOf js := of_decide_eq_true h
  apply maskOf_sound
  rw [← hh, Nat.testBit_and, hb, rotateR_sound hk hj he]
  rfl

/-- Even oracle includes a certified modular mask prefilter. -/
def maskedEven (M em : Nat) (E : Nat → Bool) (n : Nat) : Bool :=
  bitAt em (n%M) && E n

theorem maskedEven_bit {M em n : Nat} {E : Nat → Bool} (h : maskedEven M em E n = true) :
    em.testBit (n%M) = true := by
  rw [← bitAt_eq]
  exact (Bool.and_eq_true _ _).mp h |>.1

def sumCert (M em bm : Nat) (E : Nat → Bool) (K : KeyTree) (a : Nat) (js : List Nat) : Bool :=
  shortlistOK M em bm (a%M) js &&
  js.all fun j => if E (a+K.get j) then decide (a.gcd (K.get j) ≠ 1) else true

def diffShift (M a : Nat) : Nat := (M-a%M)%M

def diffCert (M em bm : Nat) (E : Nat → Bool) (K : KeyTree) (a : Nat) (js : List Nat) : Bool :=
  shortlistOK M em bm (diffShift M a) js &&
  js.all fun j => if a < K.get j then
    if E (K.get j-a) then decide (a.gcd (K.get j) ≠ 1) else true else true

theorem sumCert_sound {M em bm a b : Nat} {E : Nat → Bool} {K : KeyTree} {js : List Nat}
    (hM : 0 < M) (hb : bm.testBit (b%M) = true) (hK : K.get (b%M) = b)
    (h : sumCert M em bm E K a js = true) (he : maskedEven M em E (a+b) = true) : a.gcd b ≠ 1 := by
  have hh := (Bool.and_eq_true _ _).mp h
  have hbit := maskedEven_bit he
  have hmod : (a+b)%M = (b%M+a%M)%M := by rw [Nat.add_mod, Nat.add_comm]
  rw [hmod] at hbit
  have hm := shortlist_sound (Nat.mod_lt a hM) (Nat.mod_lt b hM) hb hbit hh.1
  have hcheck := List.all_eq_true.mp hh.2 _ hm
  have het : E (a+b) = true := (Bool.and_eq_true _ _).mp he |>.2
  simpa [hK,het] using hcheck

theorem diff_mod_shift (M a c : Nat) (hM : 0 < M) (hac : a ≤ c) :
    (c-a)%M = (c%M+diffShift M a)%M := by
  unfold diffShift
  rw [Nat.add_mod_mod]
  have h1 : (c-a+a)%M = c%M := by rw [Nat.sub_add_cancel hac]
  rw [Nat.add_mod] at h1
  have ha := Nat.mod_lt a hM
  have hc := Nat.mod_lt c hM
  have hd := Nat.mod_lt (c-a) hM
  by_cases hle : (c-a)%M+a%M < M
  · rw [Nat.mod_eq_of_lt hle] at h1
    have he : c%M + (M-a%M) = (c-a)%M + M := by omega
    rw [he, Nat.add_mod_right, Nat.mod_mod]
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ (c-a)%M+a%M), Nat.mod_eq_of_lt (by omega)] at h1
    have he : c%M + (M-a%M) = (c-a)%M := by omega
    rw [he, Nat.mod_mod]

theorem diffCert_sound {M em bm a c : Nat} {E : Nat → Bool} {K : KeyTree} {js : List Nat}
    (hM : 0 < M) (hc : bm.testBit (c%M) = true) (hK : K.get (c%M) = c)
    (hac : a < c) (h : diffCert M em bm E K a js = true)
    (he : maskedEven M em E (c-a) = true) : a.gcd c ≠ 1 := by
  have hh := (Bool.and_eq_true _ _).mp h
  have hbit := maskedEven_bit he
  rw [diff_mod_shift M a c hM (by omega)] at hbit
  have hm := shortlist_sound (Nat.mod_lt _ hM) (Nat.mod_lt c hM) hc hbit hh.1
  have hcheck := List.all_eq_true.mp hh.2 _ hm
  have het : E (c-a) = true := (Bool.and_eq_true _ _).mp he |>.2
  simpa [hK,hac,het] using hcheck

/-- A list of row certificates, indexed by the row values themselves. -/
def allSumCerts (M em bm : Nat) (E : Nat → Bool) (K : KeyTree) (rows : List (Nat × List Nat)) : Bool :=
  rows.all fun row => sumCert M em bm E K row.1 row.2

def allDiffCerts (M em bm : Nat) (E : Nat → Bool) (K : KeyTree) (rows : List (Nat × List Nat)) : Bool :=
  rows.all fun row => diffCert M em bm E K row.1 row.2

theorem allSumCerts_sound {M em bm : Nat} {E : Nat → Bool} {K : KeyTree} {rows : List (Nat × List Nat)} {bs : List Nat}
    (hM : 0 < M) (hb : bucketOK M bm K bs = true) (h : allSumCerts M em bm E K rows = true) :
    sumRows (maskedEven M em E) (rows.map Prod.fst) bs = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨row,hr,ha'⟩ := List.mem_map.mp ha
  apply List.all_eq_true.mpr
  intro b hbm
  obtain ⟨hbit,hK⟩ := bucketOK_sound hb hbm
  split
  next he =>
    apply decide_eq_true
    rw [← ha'] at he ⊢
    exact sumCert_sound hM hbit hK (List.all_eq_true.mp h _ hr) he
  next he => rfl

theorem allDiffCerts_sound {M em bm : Nat} {E : Nat → Bool} {K : KeyTree} {rows : List (Nat × List Nat)} {cs : List Nat}
    (hM : 0 < M) (hc : bucketOK M bm K cs = true) (h : allDiffCerts M em bm E K rows = true) :
    diffRows (maskedEven M em E) (rows.map Prod.fst) cs = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨row,hr,ha'⟩ := List.mem_map.mp ha
  apply List.all_eq_true.mpr
  intro c hcm
  obtain ⟨hbit,hK⟩ := bucketOK_sound hc hcm
  split
  next hac =>
    split
    next he =>
      apply decide_eq_true
      rw [← ha'] at he hac ⊢
      exact diffCert_sound hM hbit hK hac (List.all_eq_true.mp h _ hr) he
    next he => rfl
  next hac => rfl

theorem sumCert_append {M em bm : Nat} {E : Nat → Bool} {K : KeyTree} {xs ys : List (Nat × List Nat)}
    (hx : allSumCerts M em bm E K xs = true) (hy : allSumCerts M em bm E K ys = true) :
    allSumCerts M em bm E K (xs ++ ys) = true := by
  unfold allSumCerts at *
  rw [List.all_append, hx, hy]
  rfl

theorem diffCert_append {M em bm : Nat} {E : Nat → Bool} {K : KeyTree} {xs ys : List (Nat × List Nat)}
    (hx : allDiffCerts M em bm E K xs = true) (hy : allDiffCerts M em bm E K ys = true) :
    allDiffCerts M em bm E K (xs ++ ys) = true := by
  unfold allDiffCerts at *
  rw [List.all_append, hx, hy]
  rfl

#print axioms shortlist_sound
#print axioms sumCert_sound
#print axioms diffCert_sound
#print axioms allSumCerts_sound
#print axioms allDiffCerts_sound
end JSP000780.Finite
