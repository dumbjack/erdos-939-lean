module
public import Erdos939.Shards

@[expose] public section
namespace JSP000780.Finite

/-- On a nondecreasing concatenation of row blocks, only check the current
block against its own suffix. Commutativity removes the earlier b blocks,
and positivity removes earlier c blocks. Empty suffixes are vacuous. -/
def triangleCheck : List (List Nat) → Bool
  | [] => true
  | xs :: tail => checkRows xs (xs ++ tail.flatten) (xs ++ tail.flatten) && triangleCheck tail

theorem triangle_sound (chunks : List (List Nat))
    (hs : chunks.flatten.Pairwise (· ≤ ·)) (h : triangleCheck chunks = true) :
    ∀ a ∈ chunks.flatten, ∀ b ∈ chunks.flatten, ∀ c ∈ chunks.flatten,
      0 < a → 0 < b → a.gcd b = 1 → a+b ≠ c := by
  induction chunks with
  | nil => simp
  | cons xs tail ih =>
    simp only [triangleCheck, Bool.and_eq_true] at h
    have hs' : (xs ++ tail.flatten).Pairwise (· ≤ ·) := by simpa only [List.flatten_cons] using hs
    have hsep := List.pairwise_append.mp hs'
    have hr := checkRows_sound xs (xs ++ tail.flatten) (xs ++ tail.flatten) hs' hs' h.1
    have ht := ih hsep.2.1 h.2
    simp only [List.flatten_cons]
    intro a ha b hb c hc hap hbp hg he
    rcases List.mem_append.mp ha with ha' | ha'
    · exact hr a ha' b hb c hc hg he
    · rcases List.mem_append.mp hb with hb' | hb'
      · apply hr b hb' a ha c hc
        · simpa only [Nat.gcd_comm] using hg
        · simpa only [Nat.add_comm] using he
      · rcases List.mem_append.mp hc with hc' | hc'
        · have hca := hsep.2.2 c hc' a ha'
          omega
        · exact ht a ha' b hb' c hc' hap hbp hg he

theorem productRep_pos {n : Nat} (h : ProductRep n) : 0 < n := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,rfl⟩ := h
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hx) (Nat.pow_pos hy)) (Nat.pow_pos hz)) (Nat.pow_pos hw)

#print axioms triangle_sound
#print axioms productRep_pos
end JSP000780.Finite
