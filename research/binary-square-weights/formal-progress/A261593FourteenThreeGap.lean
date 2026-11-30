import A261593FourteenCyclic

namespace A261593Fourteen
open OMA.S_oeis_a261593

set_option maxRecDepth 6000 in
set_option maxHeartbeats 600000 in
private theorem table (i : Fin 14) : ∀ j l : Fin 14,
    3 ≤ s2 ((10923^2+3*(2^(i:ℕ)+2^(j:ℕ)+2^(l:ℕ)))%modulus 14) := by
  fin_cases i <;> decide +kernel

theorem three_gap_budget {C : ℕ} (oc : Odd C) (wc : s2 C=3) (u : ℤ) :
    3 ≤ shiftWeight (10923^2) (3*C) u :=
  cyclic_three (k:=14) (by decide) oc wc table u

end A261593Fourteen
#print axioms A261593Fourteen.three_gap_budget
