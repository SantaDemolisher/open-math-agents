import OMAStatements.S_oeis_a261593
import Mathlib.Data.Nat.Digits.Lemmas

/-! A pair satisfying the two-block weight equation generates infinitely many original inputs. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem separated_weight {x y t : ℕ} (hx : x<2^t) :
    s2 (x+2^t*y)=s2 x+s2 y := by
  by_cases hy : y=0
  · simp [hy,s2]
  have hl := (Nat.digits_length_le_iff (by decide : 1<2) x).2 hx
  have H := Nat.digits_append_zeroes_append_digits (b:=2) (n:=x) (m:=y)
    (k:=t-(Nat.digits 2 x).length) (by decide) (Nat.pos_of_ne_zero hy)
  rw [show (Nat.digits 2 x).length+(t-(Nat.digits 2 x).length)=t by omega] at H
  unfold s2
  rw [←H]
  simp

theorem double_weight (x : ℕ) : s2 (2*x)=s2 x := by
  by_cases hx : x=0
  · simp [hx]
  unfold s2
  rw [Nat.digits_base_mul (by decide : 1<2) (Nat.pos_of_ne_zero hx),List.sum_cons,zero_add]

theorem separated_square {a b t : ℕ} (ha : a^2<2^t) (hc : 2*a*b<2^t) :
    s2 ((a+2^t*b)^2)=s2 (a^2)+s2 (a*b)+s2 (b^2) := by
  rw [show (a+2^t*b)^2=a^2+2^t*(2*a*b+2^t*b^2) by ring]
  rw [separated_weight ha,separated_weight hc,show 2*a*b=2*(a*b) by ring,double_weight]
  omega

theorem pair_implies_infinite {a b k : ℕ} (ha : Odd a) (hb : 0<b)
    (hin : s2 a+s2 b=k) (hout : s2 (a^2)+s2 (a*b)+s2 (b^2)=k) :
    {n : ℕ | Odd n ∧ s2 n=k ∧ s2 (n^2)=k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  let q := N+a+a^2+2*a*b
  let t := q+1
  have ht : t<2^t := Nat.lt_two_pow_self
  have h₁ : a<2^t := by dsimp [t,q] at *; omega
  have h₂ : a^2<2^t := by dsimp [t,q] at *; omega
  have h₃ : 2*a*b<2^t := by dsimp [t,q] at *; omega
  have hn : N<2^t := by dsimp [t,q] at *; omega
  have hmul := Nat.mul_le_mul_left (2^t) (show 1≤b by omega)
  refine ⟨a+2^t*b,⟨?_,(separated_weight h₁).trans hin,(separated_square h₂ h₃).trans hout⟩,by omega⟩
  obtain ⟨m,hm⟩ := ha
  refine ⟨m+2^q*b,?_⟩
  rw [hm,show t=q+1 from rfl,pow_succ]
  ring

theorem weight_twelve_infinite : {n : ℕ | Odd n ∧ s2 n=12 ∧ s2 (n^2)=12}.Infinite :=
  pair_implies_infinite (a:=111) (b:=111) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end A261593Weight

#print axioms A261593Weight.separated_weight
#print axioms A261593Weight.pair_implies_infinite
#print axioms A261593Weight.weight_twelve_infinite
