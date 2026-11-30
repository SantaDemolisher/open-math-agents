import A261593ThreeAP
import A261593WeightBounds

/-! The arithmetic inside four consecutive support slopes, after fixing
the nonsimple left endpoint and removing all powers of two from the coefficients. -/

namespace A261593Weight

open OMA.S_oeis_a261593

private theorem three_plus_multiple (c : ℕ) : s2 (3+171*c)≠1 := by
  intro h
  obtain ⟨e,he⟩ := (weight_one_iff _).mp h
  have hd : 3∣(2:ℕ)^e := ⟨1+57*c,by rw [←he]; ring⟩
  have H := Nat.prime_three.dvd_of_dvd_pow hd
  norm_num at H

private theorem classify_three_times {b : ℕ} (hb : Odd b) (v : s2 (3*b)=2) :
    (s2 b=5 → b=171) ∧ (s2 b=6 → b=683) := by
  obtain ⟨j,hj,hw⟩ := odd_binomial_weight_two (h:=1) (by decide) hb v
  constructor
  · intro h
    have E : j=4 := by omega
    rw [hj,E]; decide
  · intro h
    have E : j=5 := by omega
    rw [hj,E]; decide

private theorem sum128_table (B : Fin 128) : let a := 128-(B:ℕ)
    ¬(s2 (a^2)=3 ∧ s2 (a*(B:ℕ))=2 ∧ s2 (1+(B:ℕ))=1) := by
  revert B
  decide +kernel

theorem four_block_core {A B C m n p k : ℕ}
    (hA : Odd A) (hB : Odd B) (hC : Odd C) (wa : 1 < s2 A)
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p)
    (M : m=1 → s2 (B^2+A*C)=1)
    (N : n=1 → s2 (A+B*C)=1)
    (P : p=1 → s2 (C^2+B)=1)
    (hk : k=9 ∨ k=10) (hin : s2 A+s2 B+s2 C+1=k)
    (hout : s2 (A^2)+s2 (A*B)+m+n+p+s2 C+1=k) : False := by
  have apos : 0 < A := by have H := Nat.odd_iff.mp hA; omega
  have bpos : 0 < B := by have H := Nat.odd_iff.mp hB; omega
  have cpos : 0 < C := by have H := Nat.odd_iff.mp hC; omega
  have wc := weight_pos_of_pos cpos
  have V := weight_product_ge_two wa bpos
  have U := weight_product_ge_two wa apos
  rw [←pow_two] at U
  by_cases ss : s2 (A^2)=2
  · obtain rfl : A=3 := (odd_square_weight_two_iff hA).mp ss
    have w3 : s2 3=2 := by decide
    by_cases sc : s2 C=1
    · obtain rfl : C=1 := (odd_weight_one_iff hC).mp sc
      have Bne : B≠1 := by
        rintro rfl
        have H : s2 1=1 := by decide
        omega
      have Mne : m≠1 := by
        intro sm
        have H := M sm
        rw [mul_one] at H
        exact Bne ((odd_square_plus_three hB).mp H)
      have v2 : s2 (3*B)=2 := by omega
      have b683 := (classify_three_times hB v2).2 (by omega)
      have Q := P (by omega)
      rw [b683] at Q
      exact (by decide +kernel : s2 (1^2+683)≠1) Q
    · have v2 : s2 (3*B)=2 := by omega
      have b171 := (classify_three_times hB v2).1 (by omega)
      have Q := N (by omega)
      rw [b171] at Q
      exact three_plus_multiple C Q
  · have c1 : s2 C=1 := by omega
    obtain rfl : C=1 := (odd_weight_one_iff hC).mp c1
    have Q := N (by omega)
    rw [mul_one] at Q
    obtain ⟨t,ht⟩ := (weight_one_iff _).mp Q
    have H := complement_weight_equation bpos ht
    have K := weight_pred_of_odd hB
    have T : t=7 := by omega
    rw [T] at ht
    have bsmall : B < 128 := by omega
    have Aeq : A=128-B := by omega
    apply sum128_table ⟨B,bsmall⟩
    change s2 ((128-B)^2)=3 ∧ s2 ((128-B)*B)=2 ∧ s2 (1+B)=1
    rw [←Aeq]
    exact ⟨by omega,by omega,by simpa using P (by omega)⟩

end A261593Weight

#print axioms A261593Weight.four_block_core
