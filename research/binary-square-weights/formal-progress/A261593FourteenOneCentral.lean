import A261593FourteenOneLeft
import A261593FourteenOneMiddle
import A261593FourteenOneRight
import A261593FourteenOnePair
import A261593FourteenCarry
import A261593FourteenTwoSimple

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

theorem one_endpoint_one_C {a b : ℕ} (oa : Odd a) (ob : Odd b)
    (input : s2 a+s2 b+1+1=14) (ok : compatible a b 1 1) : False := by
  have one : s2 1=1 := by decide
  have in' : s2 a+s2 b+s2 1+1=14 := by omega
  obtain ⟨wa,wb,_,bound⟩ := one_endpoint oa ob (show Odd 1 by decide) in' ok
  have pa : 0 < a := by have := Nat.odd_iff.mp oa; omega
  have pb : 0 < b := by have := Nat.odd_iff.mp ob; omega
  have ha : 1 < a := by by_contra! h; interval_cases a <;> contradiction
  have hb : 1 < b := by by_contra! h; interval_cases b <;> contradiction
  have aa := weight_product_ge_two wa pa
  have ab := weight_product_ge_two wa pb
  rw [←pow_two] at aa
  by_cases three : a=3
  · subst a; exact three_leading_two_pure ob input ok
  have aa3 : 3 ≤ s2 (a^2) := by have := (odd_square_weight_two_iff oa).mp; omega
  by_cases top : s2 (a^2)+s2 (a*b)=8
  · exact two_simple_end oa ob (show Odd 1 by decide) in' ok (by omega) (by omega)
  by_cases two : s2 (a*b)=2
  · exact one_pair_impossible oa ob ha hb (by omega) two (by omega) ok
  by_cases low : s2 (a^2)+s2 (a*b) ≤ 6
  · exact pure_three_low oa ob wa wb (by omega) (by omega) (by omega) ok
  have seven : s2 (a^2)+s2 (a*b)=7 := by omega
  have sq : s2 (a^2)=3 ∨ s2 (a^2)=4 := by omega
  obtain ⟨u,v,z,relation,eq⟩ := ok
  have orig : compatible a b 1 1 := by exact ⟨u,v,z,relation,eq⟩
  simp only [outerWeight,mixedWeight,mul_one,one_mul,one_pow,one] at eq
  have m := oddFloor_le (ob.pow (n:=2)) oa u
  have n := oddFloor_le oa ob v
  have r := oddFloor_le (show Odd 1 by decide) ob z
  by_cases M : s2 (b^2+a)=1
  · exact one_left_simple oa ob hb wb (by omega) seven sq M orig
  have N := one_middle_not_simple oa ob wa wb (by omega) seven
  by_cases R : s2 (1+b)=1
  · exact one_right_simple oa wa wb (by omega) seven sq (by rwa [add_comm]) orig
  simp only [oddFloor,M,N,R,if_false] at m n r
  omega

end A261593Fourteen
#print axioms A261593Fourteen.one_endpoint_one_C
