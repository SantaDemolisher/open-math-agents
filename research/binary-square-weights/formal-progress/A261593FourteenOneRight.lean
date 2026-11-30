import A261593FourteenOneLow
import A261593FiveAPValuations

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

theorem one_right_simple {a b : ℕ} (oa : Odd a) (wa : 1 < s2 a) (wb : 1 < s2 b)
    (input : s2 a+s2 b=12) (outer : s2 (a^2)+s2 (a*b)=7)
    (square : s2 (a^2)=3 ∨ s2 (a^2)=4)
    (r : s2 (b+1)=1) : ¬compatible a b 1 1 := by
  obtain ⟨t,eq,et⟩ := mersenne_from_weight r
  rcases square with sq|sq
  · have pr : s2 (a*b)=4 := by omega
    rcases A261593FourteenSparse.eleven_square_three oa (by omega) sq with rfl|rfl|⟨h,hh,rfl⟩
    · have T : t=9 := by rw [show s2 7=3 by decide] at input; omega
      rw [eq,T] at pr
      exfalso; revert pr; decide
    · have T : t=8 := by rw [show s2 23=4 by decide] at input; omega
      rw [eq,T] at pr
      exfalso; revert pr; decide
    · have cut : 1 < (2:ℕ)^h := Nat.one_lt_pow (by omega) (by decide)
      have W := separated_weight (y:=1) cut
      rw [mul_one,show s2 1=1 by decide,add_comm 1 (2^h)] at W
      have T : t=10 := by omega
      have B : b=1023 := by rw [eq,T]; decide
      rw [B] at pr
      by_cases e : h < 10
      · interval_cases h <;> exfalso <;> revert pr <;> decide
      · have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 10 ≤ h by omega)
        have dis := separated_weight (y:=1023) (show 1023 < 2^h by omega)
        rw [show (2^h+1)*1023=1023+2^h*1023 by ring] at pr
        have w : s2 1023=10 := by decide
        omega
  · have pr : s2 (b*a)=3 := by rw [mul_comm]; omega
    have low : 2 ≤ t := by omega
    have high : t ≤ 10 := by omega
    interval_cases t <;> subst b <;> first
      | exact (one_fixed_three_3 oa (by omega) pr).2
      | exact (one_fixed_three_7 oa (by omega) pr).2
      | exact (one_fixed_three_15 oa (by omega) pr).2
      | exact (one_fixed_three_31 oa (by omega) pr).2
      | exact (one_fixed_three_63 oa (by omega) pr).2
      | exact (one_fixed_three_127 oa (by omega) pr).2
      | exact (one_fixed_three_255 oa (by omega) pr).2
      | exact (one_fixed_three_511 oa (by omega) pr).2
      | exact (one_fixed_three_1023 oa (by omega) pr).2

end A261593Fourteen
#print axioms A261593Fourteen.one_right_simple
