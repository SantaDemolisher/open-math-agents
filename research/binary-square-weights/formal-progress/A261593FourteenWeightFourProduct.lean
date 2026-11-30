import A261593FourteenAPBudget
import A261593WeightBounds

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

def noLinearProduct (x y k d m : ℕ) : Bool :=
  (List.range (s2 x*k+s2 (y-1)+1)).all fun t =>
    let c := (2^t-y)/x
    decide (y+x*c≠2^t ∨ s2 c≠k ∨ s2 (d*c)≠m)

theorem noLinearProduct_sound {x y c k d m : ℕ} (hx : 0 < x) (hy : 0 < y) (wc : s2 c=k)
    (product : s2 (d*c)=m) (cert : noLinearProduct x y k d m=true) : s2 (y+x*c)≠1 := by
  intro one
  obtain ⟨t,et⟩ := (weight_one_iff _).mp one
  have eq := complement_weight_equation hy (show x*c+y=2^t by omega)
  have bound := weight_mul_le x c
  have tlt : t < s2 x*k+s2 (y-1)+1 := by rw [←wc]; omega
  have div : (2^t-y)/x=c := by rw [←et,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hx]
  unfold noLinearProduct at cert
  have check := of_decide_eq_true (List.all_eq_true.mp cert t (List.mem_range.mpr tlt))
  rw [div] at check
  omega

private def budget_table (j : ℕ) : Bool :=
  let B := alternatingQuotient 1 j
  let k := 9-j
  noLinearProduct 3 (B^2) k 3 4 && noLinearProduct B 9 k 3 4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem all_budget (j : Fin 9) : budget_table j=true := by
  fin_cases j <;> decide +kernel

theorem product_four_impossible {A B C D : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    (ha : 1 < s2 A) (hd : 1 < s2 D) (left : s2 (A*B)=2) (right : s2 (C*D)=4)
    (input : s2 A+s2 B+s2 C+s2 D=14) (ok : compatible A B C D) : False := by
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have pd : 0 < D := by have := Nat.odd_iff.mp od; omega
  have aa := weight_product_ge_two ha pa
  have dd := weight_product_ge_two hd pd
  rw [←pow_two] at aa dd
  have cost := outer_budget oa ob oc od ok
  unfold outerWeight at cost
  obtain rfl := (odd_square_weight_two_iff oa).mp (show s2 (A^2)=2 by omega)
  obtain rfl := (odd_square_weight_two_iff od).mp (show s2 (D^2)=2 by omega)
  have w3 : s2 3=2 := by decide
  have w9 : s2 (3^2)=2 := by decide
  have wc := weight_pos_of_pos pc
  obtain ⟨j,eqB,jw⟩ := odd_binomial_weight_two (h:=1) (by decide) ob left
  have jlt : j < 9 := by omega
  have k : s2 C=9-j := by omega
  have tabs := all_budget ⟨j,jlt⟩
  change budget_table j=true at tabs
  simp only [budget_table,Bool.and_eq_true] at tabs
  rw [←eqB] at tabs
  have prod : s2 (3*C)=4 := by rwa [mul_comm]
  have noM := noLinearProduct_sound (by decide : 0 < 3) (show 0 < B^2 by positivity) k prod tabs.1
  have noN := noLinearProduct_sound pb (by decide : 0 < 9) k prod tabs.2
  obtain ⟨u,v,z,_,budget⟩ := ok
  unfold outerWeight mixedWeight at budget
  rw [w9,left,right] at budget
  let m := shiftWeight (B^2) (3*C) u
  let n := shiftWeight (3*3) (B*C) v
  let r := shiftWeight (C^2) (B*3) z
  have mp : 0 < m := by dsimp only [m,shiftWeight]; apply weight_pos_of_pos; positivity
  have np : 0 < n := by dsimp only [n,shiftWeight]; apply weight_pos_of_pos; positivity
  have rp : 0 < r := by dsimp only [r,shiftWeight]; apply weight_pos_of_pos; positivity
  change 2+2+4+2+(m+n+r)=14 at budget
  rcases (show m=1 ∨ n=1 by omega) with one|one
  · exact noM (shift_simple ob.pow ((show Odd 3 by decide).mul oc) u one).2
  · exact noN (shift_simple ((show Odd 3 by decide).mul (show Odd 3 by decide)) (ob.mul oc) v one).2

end A261593Fourteen
#print axioms A261593Fourteen.product_four_impossible
