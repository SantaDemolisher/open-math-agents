import FactorPairsVerifier
namespace FourteenRuns
open OMA.S_oeis_a261593 FourteenTwoBlocks

/-- A weight-14 solution beyond the 2^80 search in Aloui et al., §7. -/
theorem witness_eighty_seven :
    ∃ n : ℕ, Odd n ∧ 2^86 ≤ n ∧ n < 2^87 ∧ s2 n = 14 ∧ s2 (n^2) = 14 := by
  refine ⟨77672895924776174610415617, ⟨38836447962388087305207808, rfl⟩, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · rw [←digitWeight_eq]
    decide +kernel
  · rw [←digitWeight_eq]
    decide +kernel

end FourteenRuns
#print axioms FourteenRuns.witness_eighty_seven
