module
public import Erdos939.Mask50EvOK0_0
public import Erdos939.Mask50EvOK0_1
public import Erdos939.Mask50EvOK0_2
public import Erdos939.Mask50EvOK0_3
public import Erdos939.Mask50EvOK0_4
public import Erdos939.Mask50EvOK0_5
public import Erdos939.Mask50EvOK0_6
public import Erdos939.Mask50EvOK1_0
public import Erdos939.Mask50EvOK1_1
public import Erdos939.Mask50EvOK1_2
public import Erdos939.Mask50EvOK2_0
public import Erdos939.Mask50EvOK2_1
public import Erdos939.Mask50EvOK2_2
public import Erdos939.Mask50Trees

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem m50evok0 : evenMaskOK 800119 65521 m50em0 m50em2_0 m50E0.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 7 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact m50evok0_0
  by_cases h1 : i = 1
  · subst h1; exact m50evok0_1
  by_cases h2 : i = 2
  · subst h2; exact m50evok0_2
  by_cases h3 : i = 3
  · subst h3; exact m50evok0_3
  by_cases h4 : i = 4
  · subst h4; exact m50evok0_4
  by_cases h5 : i = 5
  · subst h5; exact m50evok0_5
  have hlast : i = 6 := by omega
  subst hlast; exact m50evok0_6

theorem m50evok1 : evenMaskOK 800119 65521 m50em1 m50em2_1 m50E1.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 3 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact m50evok1_0
  by_cases h1 : i = 1
  · subst h1; exact m50evok1_1
  have hlast : i = 2 := by omega
  subst hlast; exact m50evok1_2

theorem m50evok2 : evenMaskOK 800119 65521 m50em2 m50em2_2 m50E2.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 3 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact m50evok2_0
  by_cases h1 : i = 1
  · subst h1; exact m50evok2_1
  have hlast : i = 2 := by omega
  subst hlast; exact m50evok2_2

def m50Em : Nat → Nat → Bool
  | 0 => m50ev0
  | 1 => m50ev1
  | 2 => m50ev2
  | _ => fun _ => false

theorem m50hEm : ∀ r3 n, r3 < 3 → (m50E r3).has n = true → m50Em r3 n = true := by
  intro r3 n hr h
  match r3 with
  | 0 => exact even_mem_to_masked m50evok0 h
  | 1 => exact even_mem_to_masked m50evok1 h
  | 2 => exact even_mem_to_masked m50evok2 h
  | _ + 3 => omega
end JSP000780.Finite
