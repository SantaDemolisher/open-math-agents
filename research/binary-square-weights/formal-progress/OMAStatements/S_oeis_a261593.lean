import Mathlib

namespace OMA.S_oeis_a261593
/-- The Left to Solve A261593 binary digit sum. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum
end OMA.S_oeis_a261593
