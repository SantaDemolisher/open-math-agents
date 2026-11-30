import A261593FourteenPure3Middle
import A261593FourteenPure3Pair
import A261593FourteenPure3Binom

namespace A261593ThreeFourteen
open OMA.S_oeis_a261593 A261593Weight A261593Fourteen

/-- The pure-endpoint trinomials reduce to three specific sparse-square
root weights. All other product and mixed-slot cases are closed. -/
theorem pure_sparse_square {b c : ℕ} {u : ℤ} (ob : Odd b) (oc : Odd c) (H : pureState b c u) :
    (s2 c=9 ∧ s2 (c^2)=4) ∨
    ((s2 c=10 ∨ s2 c=11) ∧ (s2 (c^2)=4 ∨ s2 (c^2)=5)) := by
  obtain ⟨_,_,upper,sq4,_⟩ := pure_limits ob oc H
  have p3 := pure_product_three_or_more ob oc H
  have m2 := pure_middle_heavy ob oc H
  have bin := pure_binomial_product ob oc H
  obtain ⟨input,budget⟩ := H
  omega

theorem pure_impossible_of_root_bounds
    (roots : ∀ c : ℕ, Odd c → (s2 c=9 → 5 ≤ s2 (c^2)) ∧
      ((s2 c=10 ∨ s2 c=11) → 6 ≤ s2 (c^2)))
    {b c : ℕ} {u : ℤ} (ob : Odd b) (oc : Odd c) : ¬pureState b c u := by
  intro H
  have R := roots c oc
  have S := pure_sparse_square ob oc H
  omega

end A261593ThreeFourteen
#print axioms A261593ThreeFourteen.pure_sparse_square
