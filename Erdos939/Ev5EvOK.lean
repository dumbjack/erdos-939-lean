module
public import Erdos939.Ev5Ev0
public import Erdos939.Ev5EvOK0_0
public import Erdos939.Ev5EvOK0_1
public import Erdos939.Ev5EvOK0_2
public import Erdos939.Ev5Ev1
public import Erdos939.Ev5EvOK1_0
public import Erdos939.Ev5Ev2
public import Erdos939.Ev5EvOK2_0
public import Erdos939.Ev5EvOK2_1
public import Erdos939.Ev5Trees

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev5evok0 : evenMaskOK 800119 65521 ev5cm0 ev5cm2_0 ev5C0.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 3 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact ev5evok0_0
  by_cases h1 : i = 1
  · subst h1; exact ev5evok0_1
  have hlast : i = 2 := by omega
  subst hlast; exact ev5evok0_2
theorem ev5evok1 : evenMaskOK 800119 65521 ev5cm1 ev5cm2_1 ev5C1.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 1 (by decide) fun i hi => ?_
  have : i = 0 := by omega
  subst this; exact ev5evok1_0
theorem ev5evok2 : evenMaskOK 800119 65521 ev5cm2 ev5cm2_2 ev5C2.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 2 (by decide) fun i hi => ?_
  by_cases h0 : i = 0
  · subst h0; exact ev5evok2_0
  have hlast : i = 1 := by omega
  subst hlast; exact ev5evok2_1

def ev5Cm : Nat → Nat → Bool
  | 0 => ev5cv0
  | 1 => ev5cv1
  | 2 => ev5cv2
  | _ => fun _ => false

theorem ev5hCm : ∀ r3 n, r3 < 3 → (ev5C r3).has n = true → ev5Cm r3 n = true := by
  intro r3 n hr h
  match r3 with
  | 0 => exact even_mem_to_masked ev5evok0 h
  | 1 => exact even_mem_to_masked ev5evok1 h
  | 2 => exact even_mem_to_masked ev5evok2 h
  | _ + 3 => omega
end JSP000780.Finite
