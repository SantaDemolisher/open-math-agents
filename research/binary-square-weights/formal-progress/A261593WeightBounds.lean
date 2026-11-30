import A261593SeparatedBlocks

/-! Binary addition, multiplication and complement estimates on the project digit sum. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem half_weight (n : ℕ) : s2 n=n%2+s2 (n/2) := by
  by_cases hn : n=0
  · subst n; decide
  · unfold s2
    rw [Nat.digits_def' (by decide : 1<2) (Nat.pos_of_ne_zero hn),List.sum_cons]

theorem weight_succ_le (n : ℕ) : s2 (n+1) ≤ s2 n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n; decide
    have I := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
    have H := half_weight n
    have K := half_weight (n+1)
    by_cases E : n%2=0
    · rw [show (n+1)/2=n/2 by omega] at K
      omega
    · rw [show (n+1)/2=n/2+1 by omega] at K
      omega

theorem weight_add_le (a b : ℕ) : s2 (a+b) ≤ s2 a+s2 b := by
  generalize hs : a+b=s
  induction s using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    by_cases hz : s=0
    · obtain rfl : a=0 := by omega
      obtain rfl : b=0 := by omega
      subst s; decide
    have hm : a/2+b/2<s := by omega
    have I := ih (a/2+b/2) hm (a/2) (b/2) rfl
    have H := half_weight a
    have K := half_weight b
    have R := half_weight s
    have C := weight_succ_le (a/2+b/2)
    by_cases E : 2≤a%2+b%2
    · rw [show s/2=a/2+b/2+1 by omega] at R
      omega
    · rw [show s/2=a/2+b/2 by omega] at R
      omega

theorem weight_mul_le (a b : ℕ) : s2 (a*b) ≤ s2 a*s2 b := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hz : a=0
    · subst a; simp [show s2 0=0 by decide]
    have I := ih (a/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))
    have H := half_weight a
    by_cases E : a%2=0
    · have he : a*b=2*((a/2)*b) := by
        calc a*b = (2*(a/2))*b := by exact congrArg (·*b) (by omega)
             _ = _ := by ring
      rw [he,double_weight, H,E,zero_add]
      exact I
    · have he : a*b=2*((a/2)*b)+b := by
        calc a*b = (2*(a/2)+1)*b := by exact congrArg (·*b) (by omega)
             _ = _ := by ring
      have Q := weight_add_le (2*((a/2)*b)) b
      rw [double_weight] at Q
      rw [he,H,show a%2=1 by omega,add_mul,one_mul]
      omega

theorem weight_complement {x t : ℕ} (hx : x<2^t) :
    s2 (2^t-1-x)+s2 x=t := by
  induction t generalizing x with
  | zero =>
    obtain rfl : x=0 := by simpa using hx
    decide
  | succ t ih =>
    have hp : 0<(2:ℕ)^t := by positivity
    have H : s2 1=1 := by decide
    rw [pow_succ] at hx ⊢
    by_cases h : x<2^t
    · have E : 2^t*2-1-x=(2^t-1-x)+2^t*1 := by omega
      rw [E,separated_weight (show 2^t-1-x<2^t by omega),H]
      have I := ih h
      omega
    · let y := x-2^t
      have hy : y<2^t := by dsimp [y]; omega
      have E : x=y+2^t*1 := by dsimp [y]; omega
      have F : 2^t*2-1-x=2^t-1-y := by dsimp [y]; omega
      have I := ih hy
      rw [F,E,separated_weight hy,H]
      omega

theorem complement_weight_equation {a u t : ℕ} (hu : 0<u) (he : a+u=2^t) :
    s2 a+s2 (u-1)=t := by
  have H := weight_complement (show u-1<2^t by omega)
  rwa [show 2^t-1-(u-1)=a by omega] at H

theorem weight_pred_of_odd {u : ℕ} (hu : Odd u) : s2 (u-1)+1=s2 u := by
  have hm := Nat.odd_iff.mp hu
  have H := half_weight u
  have K := half_weight (u-1)
  rw [show (u-1)/2=u/2 by omega] at K
  omega

end A261593Weight

#print axioms A261593Weight.weight_add_le
#print axioms A261593Weight.weight_mul_le
#print axioms A261593Weight.complement_weight_equation
