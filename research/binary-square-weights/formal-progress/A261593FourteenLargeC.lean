import A261593FourteenPowers
import A261593FourteenQuotients
import A261593FourteenSparse

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

private theorem fixed_large (a b k : ℕ) (hit : (a=3 ∧ b=683 ∧ k=5) ∨ (a=3 ∧ b=2731 ∧ k=4) ∨ (a=3 ∧ b=1367 ∧ k=4) ∨ (a=3 ∧ b=1371 ∧ k=4) ∨ (a=3 ∧ b=1387 ∧ k=4) ∨ (a=3 ∧ b=1451 ∧ k=4) ∨ (a=3 ∧ b=1707 ∧ k=4) ∨ (a=5 ∧ b=3277 ∧ k=4) ∨ (a=9 ∧ b=3641 ∧ k=4) ∨ (a=65 ∧ b=4033 ∧ k=4)) :
    noLinearPower a (b^2) k=true ∧ noLinearPower b a k=true ∧ noSquarePower b k=true := by
  rcases hit with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

private theorem three_seven {b : ℕ} (ob : Odd b) (wb : s2 b=7) (prod : s2 (3*b)=3) :
    b=1367 ∨ b=1371 ∨ b=1387 ∨ b=1451 ∨ b=1707 := by
  apply quotient_three (ok:=fun t => t=1367 ∨ t=1371 ∨ t=1387 ∨ t=1451 ∨ t=1707)
    (U:=14) (V:=13) (inv:=10923) (by decide) ob (by decide) wb prod <;> decide +kernel

private theorem reject_7 {b : ℕ} (ob : Odd b) (wb : s2 b=6) (prod : s2 (7*b)=2) : False := by
  apply quotient_two (ok:=fun _ => False) (L:=9) (inv:=439) (by decide) ob (by decide) wb prod <;> decide +kernel

private theorem reject_23 {b : ℕ} (ob : Odd b) (wb : s2 b=5) (prod : s2 (23*b)=2) : False := by
  apply quotient_two (ok:=fun _ => False) (L:=9) (inv:=423) (by decide) ob (by decide) wb prod <;> decide +kernel


theorem one_endpoint_large_C {A B C : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C)
    (input : s2 A+s2 B+s2 C+1=14) (ok : compatible A B C 1) : s2 C ≤ 3 := by
  obtain ⟨ha,hb,hc,_⟩ := one_endpoint oa ob oc input ok
  by_contra! high
  obtain ⟨u,v,z,eq,budget⟩ := ok
  have pm := mixed_lower oa ob oc (show Odd 1 by decide) eq
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have aa := weight_product_ge_two ha pa
  rw [←pow_two] at aa
  have ab := weight_product_ge_two ha pb
  simp only [outerWeight,mul_one,one_pow,show s2 1=1 by decide] at budget
  have sm : mixedWeight A B C 1 u v z ≤ 5 := by omega
  have finish (k : ℕ) (wk : s2 C=k) (hit : (A=3 ∧ B=683 ∧ k=5) ∨ (A=3 ∧ B=2731 ∧ k=4) ∨ (A=3 ∧ B=1367 ∧ k=4) ∨ (A=3 ∧ B=1371 ∧ k=4) ∨ (A=3 ∧ B=1387 ∧ k=4) ∨ (A=3 ∧ B=1451 ∧ k=4) ∨ (A=3 ∧ B=1707 ∧ k=4) ∨ (A=5 ∧ B=3277 ∧ k=4) ∨ (A=9 ∧ B=3641 ∧ k=4) ∨ (A=65 ∧ B=4033 ∧ k=4)) : False := by
    obtain ⟨x,y,t⟩ := fixed_large A B k hit
    exact noSimple_fixed oa ob oc pa pb wk x y t sm
  rcases (show s2 (A^2)=2 ∨ s2 (A^2)=3 by omega) with A2|A3
  · obtain rfl := (odd_square_weight_two_iff oa).mp A2
    have wa : s2 3=2 := by decide
    by_cases prod : s2 (3*B)=2
    · obtain ⟨j,ej,jw⟩ := odd_binomial_weight_two (h:=1) (by decide) ob prod
      rcases (show s2 C=4 ∨ s2 C=5 by omega) with wk|wk
      · have E : j=6 := by omega
        have eb : B=2731 := by rw [ej,E]; decide
        exact finish 4 wk (by omega)
      · have E : j=5 := by omega
        have eb : B=683 := by rw [ej,E]; decide
        exact finish 5 wk (by omega)
    · have wk : s2 C=4 := by omega
      have bs := three_seven ob (by omega) (by omega)
      exact finish 4 wk (by omega)
  · have prod : s2 (A*B)=2 := by omega
    have wk : s2 C=4 := by omega
    rcases A261593FourteenSparse.eleven_square_three oa (by omega) A3 with rfl|rfl|⟨h,hh,eqA⟩
    · have wa : s2 7=3 := by decide
      exact reject_7 ob (by omega) prod
    · have wa : s2 23=4 := by decide
      exact reject_23 ob (by omega) prod
    · subst A
      have cut : 1 < (2:ℕ)^h := Nat.one_lt_pow (by omega) (by decide)
      have wa := separated_weight (y:=1) cut
      rw [mul_one,show s2 1=1 by decide,add_comm 1 (2^h)] at wa
      obtain ⟨j,ej,jw⟩ := odd_binomial_weight_two (h:=h) (by omega) ob prod
      have mul : j*h=6 := by omega
      have jp : 0 < j := by by_contra! E; simp [show j=0 by omega] at mul
      have jle : j ≤ 6 := by nlinarith [Nat.mul_le_mul_left j (show 1 ≤ h by omega)]
      have hle : h ≤ 6 := by nlinarith [Nat.mul_le_mul_right h (show 1 ≤ j by omega)]
      apply finish 4 wk
      interval_cases h <;> interval_cases j <;> norm_num at mul <;> subst B <;> decide +kernel

end A261593Fourteen
#print axioms A261593Fourteen.one_endpoint_large_C
