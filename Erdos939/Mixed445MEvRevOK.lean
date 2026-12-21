module
public import Erdos939.Mixed445MEvRevOK0_0
public import Erdos939.Mixed445MEvRevOK0_1
public import Erdos939.Mixed445MEvRevOK0_2
public import Erdos939.Mixed445MEvRevOK0_3
public import Erdos939.Mixed445MEvRevOK0_4
public import Erdos939.Mixed445MEvRevOK0_5
public import Erdos939.Mixed445MEvRevOK0_6
public import Erdos939.Mixed445MEvRevOK1_0
public import Erdos939.Mixed445MEvRevOK1_1
public import Erdos939.Mixed445MEvRevOK1_2
public import Erdos939.Mixed445MEvRevOK2_0
public import Erdos939.Mixed445MEvRevOK2_1
public import Erdos939.Mixed445MEvRevOK2_2
public import Erdos939.Mask50EvOK

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50evrevok0 : evenMaskRevOK 800119 m50emRev0 m50E0.values = true := by
  refine evenMaskRevOK_of_chunks 2500 (by decide) 7 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact m50evrevok0_0
  by_cases h1 : i = 1
  · subst h1; exact m50evrevok0_1
  by_cases h2 : i = 2
  · subst h2; exact m50evrevok0_2
  by_cases h3 : i = 3
  · subst h3; exact m50evrevok0_3
  by_cases h4 : i = 4
  · subst h4; exact m50evrevok0_4
  by_cases h5 : i = 5
  · subst h5; exact m50evrevok0_5
  have hlast : i = 6 := by omega
  subst hlast; exact m50evrevok0_6

theorem m50evrevok1 : evenMaskRevOK 800119 m50emRev1 m50E1.values = true := by
  refine evenMaskRevOK_of_chunks 2500 (by decide) 3 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact m50evrevok1_0
  by_cases h1 : i = 1
  · subst h1; exact m50evrevok1_1
  have hlast : i = 2 := by omega
  subst hlast; exact m50evrevok1_2

theorem m50evrevok2 : evenMaskRevOK 800119 m50emRev2 m50E2.values = true := by
  refine evenMaskRevOK_of_chunks 2500 (by decide) 3 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact m50evrevok2_0
  by_cases h1 : i = 1
  · subst h1; exact m50evrevok2_1
  have hlast : i = 2 := by omega
  subst hlast; exact m50evrevok2_2

def m50EmRev : Nat → Nat → Bool
  | 0 => m50evRev0
  | 1 => m50evRev1
  | 2 => m50evRev2
  | _ => fun _ => false

theorem m50hEmRev : ∀ r3 n, r3 < 3 → (m50E r3).has n = true → m50EmRev r3 n = true := by
  intro r3 n hr h
  match r3 with
  | 0 => exact even_mem_to_maskedRev_of_em m50evok0 m50evrevok0 h
  | 1 => exact even_mem_to_maskedRev_of_em m50evok1 m50evrevok1 h
  | 2 => exact even_mem_to_maskedRev_of_em m50evok2 m50evrevok2 h
  | _ + 3 => omega
end JSP000780.Finite
