import A261593FourteenCyclic
import A261593FourteenDoubleProduct

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

def closesOne (a b : ℕ) : Bool :=
  (List.range 22).any fun k => decide (0 < k) && (List.range k).all fun i =>
    decide (14 < outerWeight a b 1 1+s2 ((b^2+2^i*a)%modulus k)+oddFloor a b+oddFloor 1 b)

theorem closesOne_sound {a b : ℕ} (oa : Odd a) (ob : Odd b) (check : closesOne a b=true) :
    ¬compatible a b 1 1 := by
  simp only [closesOne,List.any_eq_true,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨k,_,hk,all⟩ := check
  rintro ⟨u,v,z,_,eq⟩
  obtain ⟨i,ineq⟩ := cycle_relative k hk (b^2) a u
  have excess := all (i:ℕ) i.isLt
  have mid := oddFloor_le oa ob v
  have last := oddFloor_le (show Odd 1 by decide) ob z
  simp only [mixedWeight,mul_one,one_pow] at eq
  omega

end A261593Fourteen
#print axioms A261593Fourteen.closesOne_sound
