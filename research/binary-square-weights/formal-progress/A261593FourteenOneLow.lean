import A261593FourteenOneTripleRows
import A261593FourteenTripleProduct

namespace A261593Fourteen
open A261593Carry OMA.S_oeis_a261593 A261593Weight A261593Residual A261593FourteenTrinomial

theorem pure_three_low {a b : ℕ} (oa : Odd a) (ob : Odd b) (wa : 1 < s2 a)
    (wb : 1 < s2 b) (input : s2 a+s2 b=12) (prod : s2 (a*b)=3)
    (sq : s2 (a^2)=3) : ¬compatible a b 1 1 := by
  rcases A261593FourteenSparse.eleven_square_three oa (by omega) sq with rfl|rfl|⟨h,hh,rfl⟩
  · exact (one_fixed_three_7 ob (by rw [show s2 7=3 by decide] at input; omega) prod).1
  · exact (one_fixed_three_23 ob (by rw [show s2 23=4 by decide] at input; omega) prod).1
  · have cut : 1 < (2:ℕ)^h := Nat.one_lt_pow (by omega) (by decide)
    have weight := separated_weight (y:=1) cut
    rw [mul_one,show s2 1=1 by decide,add_comm 1 (2^h)] at weight
    have bw : s2 b=10 := by omega
    obtain ⟨u,v,hu,hv,eq⟩ := odd_weight_three_form (oa.mul ob) prod
    have cap := binomial_exponent_bounded hh hu hv eq (by omega : 2 < s2 b)
    have cap' : h ≤ 9 := by omega
    interval_cases h <;> first | exact (one_fixed_three_5 ob bw prod).1 |
      exact (one_fixed_three_9 ob bw prod).1 | exact (one_fixed_three_17 ob bw prod).1 |
      exact (one_fixed_three_33 ob bw prod).1 | exact (one_fixed_three_65 ob bw prod).1 |
      exact (one_fixed_three_129 ob bw prod).1 | exact (one_fixed_three_257 ob bw prod).1 |
      exact (one_fixed_three_513 ob bw prod).1

end A261593Fourteen
#print axioms A261593Fourteen.pure_three_low
