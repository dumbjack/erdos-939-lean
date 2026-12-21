module
public import Erdos939.Mixed445DEvRevOK0_0
public import Erdos939.Mixed445DEvRevOK0_1
public import Erdos939.Mixed445DEvRevOK1_0
public import Erdos939.Mixed445DEvRevOK2_0
public import Erdos939.Mixed445DTrees

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem d51evrevok0 : evenMaskRev2OK 800119 65521 d51emRev0 d51em2_0 d51E0.values = true := by
  refine evenMaskRev2OK_of_chunks 2500 (by decide) 2 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact d51evrevok0_0
  have hlast : i = 1 := by omega
  subst hlast; exact d51evrevok0_1

theorem d51evrevok1 : evenMaskRev2OK 800119 65521 d51emRev1 d51em2_1 d51E1.values = true := by
  refine evenMaskRev2OK_of_chunks 2500 (by decide) 1 (by decide) fun i hi => ?_
  have hlast : i = 0 := by omega
  subst hlast; exact d51evrevok1_0

theorem d51evrevok2 : evenMaskRev2OK 800119 65521 d51emRev2 d51em2_2 d51E2.values = true := by
  refine evenMaskRev2OK_of_chunks 2500 (by decide) 1 (by decide) fun i hi => ?_
  have hlast : i = 0 := by omega
  subst hlast; exact d51evrevok2_0

def d51EmRev : Nat → Nat → Bool
  | 0 => d51evRev0
  | 1 => d51evRev1
  | 2 => d51evRev2
  | _ => fun _ => false

theorem d51hEmRev : ∀ r3 n, r3 < 3 → (d51E r3).has n = true → d51EmRev r3 n = true := by
  intro r3 n hr h
  match r3 with
  | 0 => exact even_mem_to_maskedRev2 d51evrevok0 h
  | 1 => exact even_mem_to_maskedRev2 d51evrevok1 h
  | 2 => exact even_mem_to_maskedRev2 d51evrevok2 h
  | _ + 3 => omega
end JSP000780.Finite
