module
public import Erdos939.Ev6Ev0
public import Erdos939.Ev6EvOK0_0
public import Erdos939.Ev6Ev1
public import Erdos939.Ev6EvOK1_0
public import Erdos939.Ev6Ev2
public import Erdos939.Ev6EvOK2_0
public import Erdos939.Ev6Trees

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem ev6evok0 : evenMaskOK 400009 65521 ev6cm0 ev6cm2_0 ev6C0.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 1 (by decide) fun i hi => ?_
  have : i = 0 := by omega
  subst this; exact ev6evok0_0
theorem ev6evok1 : evenMaskOK 400009 65521 ev6cm1 ev6cm2_1 ev6C1.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 1 (by decide) fun i hi => ?_
  have : i = 0 := by omega
  subst this; exact ev6evok1_0
theorem ev6evok2 : evenMaskOK 400009 65521 ev6cm2 ev6cm2_2 ev6C2.values = true := by
  refine evenMaskOK_of_chunks 2500 (by decide) 1 (by decide) fun i hi => ?_
  have : i = 0 := by omega
  subst this; exact ev6evok2_0

def ev6Cm : Nat → Nat → Bool
  | 0 => ev6cv0
  | 1 => ev6cv1
  | 2 => ev6cv2
  | _ => fun _ => false

theorem ev6hCm : ∀ r3 n, r3 < 3 → (ev6C r3).has n = true → ev6Cm r3 n = true := by
  intro r3 n hr h
  match r3 with
  | 0 => exact even_mem_to_masked ev6evok0 h
  | 1 => exact even_mem_to_masked ev6evok1 h
  | 2 => exact even_mem_to_masked ev6evok2 h
  | _ + 3 => omega
end JSP000780.Finite
