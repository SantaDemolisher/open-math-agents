import A261593FourteenAPBudget
import A261593WeightBounds

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

def noLinearPower (x y k : ℕ) : Bool :=
  (List.range (s2 x*k+s2 (y-1)+1)).all fun t =>
    let c := (2^t-y)/x
    decide (y+x*c≠2^t ∨ s2 c≠k)

def noSquarePower (y k : ℕ) : Bool :=
  (List.range (k*k+s2 (y-1)+1)).all fun t =>
    let c := Nat.sqrt (2^t-y)
    decide (c^2+y≠2^t ∨ s2 c≠k)

theorem noLinearPower_sound {x y c k : ℕ} (hx : 0 < x) (hy : 0 < y) (wc : s2 c=k)
    (cert : noLinearPower x y k=true) : s2 (y+x*c)≠1 := by
  intro one
  obtain ⟨t,et⟩ := (weight_one_iff _).mp one
  have eq := complement_weight_equation hy (show x*c+y=2^t by omega)
  have bound := weight_mul_le x c
  have tlt : t < s2 x*k+s2 (y-1)+1 := by rw [←wc]; omega
  have div : (2^t-y)/x=c := by rw [←et,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hx]
  unfold noLinearPower at cert
  have check := of_decide_eq_true (List.all_eq_true.mp cert t (List.mem_range.mpr tlt))
  rw [div] at check
  exact (check.resolve_left (by omega)) wc

theorem noSquarePower_sound {y c k : ℕ} (hy : 0 < y) (wc : s2 c=k)
    (cert : noSquarePower y k=true) : s2 (c^2+y)≠1 := by
  intro one
  obtain ⟨t,et⟩ := (weight_one_iff _).mp one
  have eq := complement_weight_equation hy et
  have bound := weight_mul_le c c
  rw [←pow_two] at bound
  have tlt : t < k*k+s2 (y-1)+1 := by rw [←wc]; omega
  have sq : Nat.sqrt (2^t-y)=c := by rw [←et,Nat.add_sub_cancel,Nat.sqrt_eq']
  unfold noSquarePower at cert
  have check := of_decide_eq_true (List.all_eq_true.mp cert t (List.mem_range.mpr tlt))
  rw [sq] at check
  exact (check.resolve_left (by omega)) wc

/-- A fixed left endpoint and its neighbor cannot give a mixed budget ≤5
if all three single-bit slots are ruled out from the third input weight. -/
theorem noSimple_fixed {A B C k : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C)
    (wa : 0 < A) (wb : 0 < B) (wc : s2 C=k)
    (left : noLinearPower A (B^2) k=true) (mid : noLinearPower B A k=true)
    (right : noSquarePower B k=true) {u v z : ℤ}
    (small : mixedWeight A B C 1 u v z ≤ 5) : False := by
  let m := shiftWeight (B^2) (A*C) u
  let n := shiftWeight (A*1) (B*C) v
  let r := shiftWeight (C^2) (B*1) z
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have mp : 0 < m := by dsimp only [m,shiftWeight]; apply weight_pos_of_pos; positivity
  have np : 0 < n := by dsimp only [n,shiftWeight]; apply weight_pos_of_pos; positivity
  have rp : 0 < r := by dsimp only [r,shiftWeight]; apply weight_pos_of_pos; positivity
  change m+n+r ≤ 5 at small
  rcases (show m=1 ∨ n=1 ∨ r=1 by omega) with h|h|h
  · exact (noLinearPower_sound wa (by positivity) wc left) ((shift_simple ob.pow (oa.mul oc) u h).2)
  · apply noLinearPower_sound wb wa wc mid
    simpa only [mul_one] using (shift_simple (oa.mul (show Odd 1 by decide)) (ob.mul oc) v h).2
  · apply noSquarePower_sound wb wc right
    simpa only [mul_one] using (shift_simple oc.pow (ob.mul (show Odd 1 by decide)) z h).2

end A261593Fourteen
#print axioms A261593Fourteen.noSimple_fixed
