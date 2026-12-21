module
public import Erdos939.Scan

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def pilot : List Nat := [1, 16, 32, 64, 81, 128, 243, 256, 512, 625, 729, 1024, 1296, 2048, 2187, 2401, 2592, 3125, 3888, 4096, 5184, 6561, 7776, 8192, 10000, 10368, 11664, 14641, 15552, 15625, 16384, 16807, 19683, 20000, 20736, 23328, 28561, 31104, 32768, 34992, 38416, 40000, 41472, 46656, 50000, 50625, 59049, 62208]
theorem pilot_sorted : pilot.Pairwise (· ≤ ·) := ordered_sound _ (by decide)
theorem pilot_checked : checkRows pilot pilot pilot = true := by decide
theorem pilot_no_coprime_sum : ∀ a ∈ pilot, ∀ b ∈ pilot, ∀ c ∈ pilot, a.gcd b = 1 → a+b ≠ c :=
  checkRows_sound _ _ _ pilot_sorted pilot_sorted pilot_checked
#print axioms pilot_sorted
#print axioms pilot_checked
#print axioms pilot_no_coprime_sum
end JSP000780.Finite
