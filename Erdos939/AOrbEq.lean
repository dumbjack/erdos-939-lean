module
public import Erdos939.OSqOrb0
public import Erdos939.OSqOrb1
public import Erdos939.OSqOrb2
public import Erdos939.OSqOrb3
public import Erdos939.ONsOrb0
public import Erdos939.ONsOrb1
public import Erdos939.ONsOrb2
public import Erdos939.ONsOrb3
public import Erdos939.ONsOrb4
public import Erdos939.OSqAll
public import Erdos939.ONsAll

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem oSqOrbEq_0 {r : Nat} (hr : r < 240) (ho : orbit15 r = 0) : oSqAll r = oSqOrb0 r := by
  have h240 : (List.range 240).all (fun k => decide (orbit15 k ≠ 0 ∨ k ∈ [0,15,30,45,60,75,90,105,120,135,150,165,180,195,210,225])) = true := by decide
  have hm := of_decide_eq_true (List.all_eq_true.mp h240 r (List.mem_range.mpr hr))
  rcases hm with hne | hmem
  · exact absurd ho hne
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem oNsOrbEq_0 {r : Nat} (hr : r < 240) (ho : orbit15 r = 0) : oNsAll r = oNsOrb0 r := by
  have h240 : (List.range 240).all (fun k => decide (orbit15 k ≠ 0 ∨ k ∈ [0,15,30,45,60,75,90,105,120,135,150,165,180,195,210,225])) = true := by decide
  have hm := of_decide_eq_true (List.all_eq_true.mp h240 r (List.mem_range.mpr hr))
  rcases hm with hne | hmem
  · exact absurd ho hne
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem oSqOrbEq_1 {r : Nat} (hr : r < 240) (ho : orbit15 r = 1) : oSqAll r = oSqOrb1 r := by
  have h240 : (List.range 240).all (fun k => decide (orbit15 k ≠ 1 ∨ k ∈ [5,10,20,25,35,40,50,55,65,70,80,85,95,100,110,115,125,130,140,145,155,160,170,175,185,190,200,205,215,220,230,235])) = true := by decide
  have hm := of_decide_eq_true (List.all_eq_true.mp h240 r (List.mem_range.mpr hr))
  rcases hm with hne | hmem
  · exact absurd ho hne
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem oNsOrbEq_1 {r : Nat} (hr : r < 240) (ho : orbit15 r = 1) : oNsAll r = oNsOrb1 r := by
  have h240 : (List.range 240).all (fun k => decide (orbit15 k ≠ 1 ∨ k ∈ [5,10,20,25,35,40,50,55,65,70,80,85,95,100,110,115,125,130,140,145,155,160,170,175,185,190,200,205,215,220,230,235])) = true := by decide
  have hm := of_decide_eq_true (List.all_eq_true.mp h240 r (List.mem_range.mpr hr))
  rcases hm with hne | hmem
  · exact absurd ho hne
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem oSqOrbEq_2 {r : Nat} (hr : r < 240) (ho : orbit15 r = 2) : oSqAll r = oSqOrb2 r := by
  have h240 : (List.range 240).all (fun k => decide (orbit15 k ≠ 2 ∨ k ∈ [3,6,9,12,18,21,24,27,33,36,39,42,48,51,54,57,63,66,69,72,78,81,84,87,93,96,99,102,108,111,114,117,123,126,129,132,138,141,144,147,153,156,159,162,168,171,174,177,183,186,189,192,198,201,204,207,213,216,219,222,228,231,234,237])) = true := by decide
  have hm := of_decide_eq_true (List.all_eq_true.mp h240 r (List.mem_range.mpr hr))
  rcases hm with hne | hmem
  · exact absurd ho hne
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem oNsOrbEq_2 {r : Nat} (hr : r < 240) (ho : orbit15 r = 2) : oNsAll r = oNsOrb2 r := by
  have h240 : (List.range 240).all (fun k => decide (orbit15 k ≠ 2 ∨ k ∈ [3,6,9,12,18,21,24,27,33,36,39,42,48,51,54,57,63,66,69,72,78,81,84,87,93,96,99,102,108,111,114,117,123,126,129,132,138,141,144,147,153,156,159,162,168,171,174,177,183,186,189,192,198,201,204,207,213,216,219,222,228,231,234,237])) = true := by decide
  have hm := of_decide_eq_true (List.all_eq_true.mp h240 r (List.mem_range.mpr hr))
  rcases hm with hne | hmem
  · exact absurd ho hne
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem oSqOrbEq_3 {r : Nat} (hr : r < 240) (ho : orbit15 r = 3) : oSqAll r = oSqOrb3 r := by
  have h240 : (List.range 240).all (fun k => decide (orbit15 k ≠ 3 ∨ k ∈ [1,2,4,8,16,17,19,23,31,32,34,38,46,47,49,53,61,62,64,68,76,77,79,83,91,92,94,98,106,107,109,113,121,122,124,128,136,137,139,143,151,152,154,158,166,167,169,173,181,182,184,188,196,197,199,203,211,212,214,218,226,227,229,233])) = true := by decide
  have hm := of_decide_eq_true (List.all_eq_true.mp h240 r (List.mem_range.mpr hr))
  rcases hm with hne | hmem
  · exact absurd ho hne
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem oNsOrbEq_3 {r : Nat} (hr : r < 240) (ho : orbit15 r = 3) : oNsAll r = oNsOrb3 r := by
  have h240 : (List.range 240).all (fun k => decide (orbit15 k ≠ 3 ∨ k ∈ [1,2,4,8,16,17,19,23,31,32,34,38,46,47,49,53,61,62,64,68,76,77,79,83,91,92,94,98,106,107,109,113,121,122,124,128,136,137,139,143,151,152,154,158,166,167,169,173,181,182,184,188,196,197,199,203,211,212,214,218,226,227,229,233])) = true := by decide
  have hm := of_decide_eq_true (List.all_eq_true.mp h240 r (List.mem_range.mpr hr))
  rcases hm with hne | hmem
  · exact absurd ho hne
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem oNsOrbEq_4 {r : Nat} (hr : r < 240) (ho : orbit15 r = 4) : oNsAll r = oNsOrb4 r := by
  have h240 : (List.range 240).all (fun k => decide (orbit15 k ≠ 4 ∨ k ∈ [7,11,13,14,22,26,28,29,37,41,43,44,52,56,58,59,67,71,73,74,82,86,88,89,97,101,103,104,112,116,118,119,127,131,133,134,142,146,148,149,157,161,163,164,172,176,178,179,187,191,193,194,202,206,208,209,217,221,223,224,232,236,238,239])) = true := by decide
  have hm := of_decide_eq_true (List.all_eq_true.mp h240 r (List.mem_range.mpr hr))
  rcases hm with hne | hmem
  · exact absurd ho hne
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem aSq_ra_mem_0 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hp : v % 2 = 0) (hu : (oSqAll (u % 240)).has u = true) : (2 ^ v * u) % 240 ∈ [0,16,64,96,144,160] := by
  have hu_k : u % 240 ∈ [1,9,25,49,81,105,121,129,145,169,201,225] := oSqAll_has_mem hu
  have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun ru => (List.range' 4 61).all (fun v => if v % 2 = 0 then decide ((2 ^ v * ru) % 240 ∈ [0,16,64,96,144,160]) else true)) = true := by decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk _ hu_k) v (List.mem_range'_1.mpr (by omega))
  simp only [hp, ↓reduceIte, decide_eq_true_eq] at h1
  rwa [← Nat.mul_mod_mod]
theorem aSq_ra_mem_1 {v u : Nat} (hv4 : 4 ≤ v) (hv64 : v ≤ 64) (hp : v % 2 = 1) (hu : (oSqAll (u % 240)).has u = true) : (2 ^ v * u) % 240 ∈ [0,32,48,80,128,192] := by
  have hu_k : u % 240 ∈ [1,9,25,49,81,105,121,129,145,169,201,225] := oSqAll_has_mem hu
  have hchk : ([1,9,25,49,81,105,121,129,145,169,201,225] : List Nat).all (fun ru => (List.range' 4 61).all (fun v => if v % 2 = 1 then decide ((2 ^ v * ru) % 240 ∈ [0,32,48,80,128,192]) else true)) = true := by decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk _ hu_k) v (List.mem_range'_1.mpr (by omega))
  simp only [hp, ↓reduceIte, decide_eq_true_eq] at h1
  rwa [← Nat.mul_mod_mod]
end JSP000780.Finite
