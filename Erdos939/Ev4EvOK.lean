module
public import Erdos939.Ev4Ev0
public import Erdos939.Ev4EvOK0_0
public import Erdos939.Ev4EvOK0_1
public import Erdos939.Ev4EvOK0_2
public import Erdos939.Ev4EvOK0_3
public import Erdos939.Ev4Ev1
public import Erdos939.Ev4EvOK1_0
public import Erdos939.Ev4EvOK1_1
public import Erdos939.Ev4EvOK1_2
public import Erdos939.Ev4Ev2
public import Erdos939.Ev4EvOK2_0
public import Erdos939.Ev4Trees

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev4evok0 : evenMaskOK 1600033 65521 ev4cm0 ev4cm2_0 ev4C0.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 4 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact ev4evok0_0
  by_cases h1 : i = 1
  · subst h1; exact ev4evok0_1
  by_cases h2 : i = 2
  · subst h2; exact ev4evok0_2
  have hlast : i = 3 := by omega
  subst hlast; exact ev4evok0_3
theorem ev4evok1 : evenMaskOK 1600033 65521 ev4cm1 ev4cm2_1 ev4C1.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 3 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact ev4evok1_0
  by_cases h1 : i = 1
  · subst h1; exact ev4evok1_1
  have hlast : i = 2 := by omega
  subst hlast; exact ev4evok1_2
theorem ev4evok2 : evenMaskOK 1600033 65521 ev4cm2 ev4cm2_2 ev4C2.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 1 (by decide) fun i hi => ?_
  have : i = 0 := by omega
  subst this; exact ev4evok2_0

def ev4Cm : Nat → Nat → Bool
  | 0 => ev4cv0
  | 1 => ev4cv1
  | 2 => ev4cv2
  | _ => fun _ => false

theorem ev4hCm : ∀ r3 n, r3 < 3 → (ev4C r3).has n = true → ev4Cm r3 n = true := by
  intro r3 n hr h
  match r3 with
  | 0 => exact even_mem_to_masked ev4evok0 h
  | 1 => exact even_mem_to_masked ev4evok1 h
  | 2 => exact even_mem_to_masked ev4evok2 h
  | _ + 3 => omega
end JSP000780.Finite
