module
public import Lean

@[expose] public section

namespace JSP000780.Finite

/-- Merge a sorted list of possible b with a sorted list of possible c. A true
result certifies that no coprime pair with the fixed a satisfies a+b=c.
Fuel exhaustion with both lists nonempty fails closed. -/
def scan (a : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], _ => true
  | _, _, [] => true
  | 0, _ :: _, _ :: _ => false
  | fuel+1, b :: bs, c :: cs =>
    if a+b < c then scan a fuel bs (c::cs)
    else if c < a+b then scan a fuel (b::bs) cs
    else if a.gcd b = 1 then false
    else scan a fuel bs (c::cs)

/-- Soundness is independent of the fuel value; an exhausted scan cannot pass. -/
theorem scan_sound (a fuel : Nat) (bs cs : List Nat)
    (hb : bs.Pairwise (· ≤ ·)) (hc : cs.Pairwise (· ≤ ·))
    (h : scan a fuel bs cs = true) :
    ∀ b ∈ bs, ∀ c ∈ cs, a.gcd b = 1 → a+b ≠ c := by
  induction fuel generalizing bs cs with
  | zero =>
    cases bs with
    | nil => simp
    | cons b bs =>
      cases cs with
      | nil => simp
      | cons c cs => simp [scan] at h
  | succ fuel ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      cases cs with
      | nil => simp
      | cons c cs =>
        have hb' := List.pairwise_cons.mp hb
        have hc' := List.pairwise_cons.mp hc
        simp only [scan] at h
        split at h
        next hlt =>
          have hr := ih bs (c::cs) hb'.2 hc h
          intro x hx y hy hg he
          rcases List.mem_cons.mp hx with rfl | hx
          · rcases List.mem_cons.mp hy with rfl | hy
            · omega
            · have := hc'.1 y hy
              omega
          · exact hr x hx y hy hg he
        next hnlt =>
          split at h
          next hgt =>
            have hr := ih (b::bs) cs hb hc'.2 h
            intro x hx y hy hg he
            rcases List.mem_cons.mp hy with rfl | hy
            · rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · have := hb'.1 x hx
                omega
            · exact hr x hx y hy hg he
          next hngt =>
            split at h
            next hg => contradiction
            next hng =>
              have hr := ih bs (c::cs) hb'.2 hc h
              intro x hx y hy hg he
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hng hg
              · exact hr x hx y hy hg he

/-- Sorted lists of candidates need not be identical. -/
def checkRows (as bs cs : List Nat) : Bool :=
  as.all fun a => scan a (bs.length + cs.length) bs cs

theorem checkRows_sound (as bs cs : List Nat)
    (hb : bs.Pairwise (· ≤ ·)) (hc : cs.Pairwise (· ≤ ·))
    (h : checkRows as bs cs = true) :
    ∀ a ∈ as, ∀ b ∈ bs, ∀ c ∈ cs, a.gcd b = 1 → a+b ≠ c := by
  intro a ha
  exact scan_sound a _ bs cs hb hc (List.all_eq_true.mp h a ha)

/-- Adjacent monotonicity can be checked in linear time instead of quadratic Pairwise. -/
def ordered : List Nat → Bool
  | [] => true
  | [_] => true
  | a::b::xs => decide (a ≤ b) && ordered (b::xs)

theorem ordered_sound (xs : List Nat) (h : ordered xs = true) :
    xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b xs =>
      have h' := (Bool.and_eq_true _ _).mp h
      have hab : a ≤ b := of_decide_eq_true h'.1
      have hb := ih h'.2
      apply List.pairwise_cons.mpr
      refine ⟨?_, hb⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · exact Nat.le_trans hab ((List.pairwise_cons.mp hb).1 c hc)

#print axioms ordered_sound
#print axioms scan_sound
#print axioms checkRows_sound
end JSP000780.Finite
