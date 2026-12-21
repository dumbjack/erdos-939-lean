module
public import Erdos939.OSqAll
public import Erdos939.ONsAll

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def IsASq (v u a : Nat) : Prop := 4 ≤ v ∧ v ≤ 64 ∧ v % 2 = 0 ∧ u % 2 = 1 ∧ a = 2 ^ v * u ∧ (oSqAll (u % 240)).has u = true
def IsA2Sq (v u a : Nat) : Prop := 4 ≤ v ∧ v ≤ 64 ∧ v % 2 = 1 ∧ u % 2 = 1 ∧ a = 2 ^ v * u ∧ (oSqAll (u % 240)).has u = true
def IsANs (v u a : Nat) : Prop := 4 ≤ v ∧ v ≤ 64 ∧ u % 2 = 1 ∧ a = 2 ^ v * u ∧ (oNsAll (u % 240)).has u = true
def IsA (ak a : Nat) : Prop :=
  match ak with
  | 0 => ∃ v u, IsASq v u a
  | 1 => ∃ v u, IsA2Sq v u a
  | 2 => ∃ v u, IsANs v u a
  | _ => ∃ v u, IsASq v u a ∨ IsA2Sq v u a ∨ IsANs v u a
def IsABand (bd ak ra a : Nat) : Prop := IsA ak a ∧ a < (match bd with | 0 => sieveOddB55 | 1 => sieveOddB62 | _ => sieveOddAhi2) ∧ a % 240 = ra
end JSP000780.Finite
