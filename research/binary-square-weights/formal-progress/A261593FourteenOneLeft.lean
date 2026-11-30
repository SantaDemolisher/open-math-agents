import A261593FourteenFourSquare
import A261593FourteenOneLow

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

private theorem low_seven {a b : ℕ} (ob : Odd b) (hb : 1 < b)
    (m : s2 (b^2+a)=1) : a%8=7 := by
  obtain ⟨t,e⟩ := (weight_one_iff _).mp m
  have odd := Nat.odd_iff.mp ob
  have cut : 3 ≤ t := by
    by_contra! ht
    interval_cases t <;> norm_num at e <;> nlinarith [show 3 ≤ b by omega]
  have de : 8∣(2:ℕ)^t := pow_dvd_pow 2 cut
  have eq : (b^2+a)%8=0 := by rw [e,Nat.mod_eq_zero_of_dvd de]
  have z : b%8=1 ∨ b%8=3 ∨ b%8=5 ∨ b%8=7 := by omega
  rw [Nat.add_mod,pow_two,Nat.mul_mod] at eq
  rcases z with h|h|h|h <;> rw [h] at eq <;> omega

theorem one_left_simple {a b : ℕ} (oa : Odd a) (ob : Odd b) (hb : 1 < b)
    (wb : 1 < s2 b) (input : s2 a+s2 b=12) (outer : s2 (a^2)+s2 (a*b)=7)
    (square : s2 (a^2)=3 ∨ s2 (a^2)=4)
    (m : s2 (b^2+a)=1) : ¬compatible a b 1 1 := by
  have sev := low_seven ob hb m
  rcases square with sq|sq
  · rcases A261593FourteenSparse.eleven_square_three oa (by omega) sq with rfl|rfl|⟨h,hh,rfl⟩
    · exact False.elim ((noSquarePower_sound (by decide : 0 < 7)
        (show s2 b=9 by rw [show s2 7=3 by decide] at input; omega) (by decide +kernel)) m)
    · exact False.elim ((noSquarePower_sound (by decide : 0 < 23)
        (show s2 b=8 by rw [show s2 23=4 by decide] at input; omega) (by decide +kernel)) m)
    · rcases (show h=2 ∨ 3 ≤ h by omega) with rfl|big
      · norm_num at sev
      · have dvd : 8∣(2:ℕ)^h := pow_dvd_pow 2 big
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd] at sev
        norm_num at sev
  · have pr : s2 (a*b)=3 := by omega
    rcases A261593FourteenSquare.seven_mod_eight sev (by omega) sq with rfl|rfl|rfl
    · exact (one_fixed_three_15 ob (by rw [show s2 15=4 by decide] at input; omega) pr).1
    · exact (one_fixed_three_47 ob (by rw [show s2 47=5 by decide] at input; omega) pr).1
    · exact (one_fixed_three_111 ob (by rw [show s2 111=6 by decide] at input; omega) pr).1

end A261593Fourteen
#print axioms A261593Fourteen.one_left_simple
