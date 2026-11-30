import A261593ThreeAPHeavyEnds
import A261593WeightBounds

/-! Exclusion of every arithmetic-progression triple at k=9 and 10. -/

namespace A261593Weight

open OMA.S_oeis_a261593

private def centeredLeaf (t b : ℕ) : Prop :=
  let a := 2^t-b^2
  Odd a → Odd b → 2 ≤ s2 b → 6 ≤ s2 a →
    (s2 a+s2 b+1=9 ∨ s2 a+s2 b+1=10) →
    s2 a ≠ s2 (a^2)+s2 (a*b)+1

private instance (t b : ℕ) : Decidable (centeredLeaf t b) := by
  unfold centeredLeaf
  infer_instance

private theorem centered_table (t : Fin 15) : ∀ b : Fin 128, centeredLeaf t b := by
  fin_cases t <;> decide +kernel

private theorem centered_square_simple {A B : ℕ} (hA : Odd A) (hB : Odd B)
    (wa : 6 ≤ s2 A) (wb : 2 ≤ s2 B) (wt : s2 A+s2 B+1=9 ∨ s2 A+s2 B+1=10)
    (hm : s2 (B^2+A)=1) (eq : s2 A=s2 (A^2)+s2 (A*B)+1) : False := by
  obtain ⟨t,ht⟩ := (weight_one_iff _).mp hm
  have H := complement_weight_equation (show 0<B^2 by
    have := Nat.odd_iff.mp hB
    exact pow_pos (by omega) _) ((add_comm A (B^2)).trans ht)
  have K := weight_pred_of_odd (u:=B^2) hB.pow
  have Q := weight_mul_le B B
  rw [←pow_two] at Q
  have T : t≤14 := by
    by_cases E : s2 B=2
    · rw [E] at Q
      omega
    · have E' : s2 B=3 := by omega
      rw [E'] at Q
      omega
  have P := Nat.pow_le_pow_right (by decide : 0<2) T
  have Bsmall : B<128 := by
    by_contra! hn
    have L := Nat.pow_le_pow_left hn 2
    have O := Nat.odd_iff.mp hA
    omega
  have E : 2^t-B^2=A := by omega
  have F := centered_table ⟨t,by omega⟩ ⟨B,Bsmall⟩
  change Odd (2^t-B^2) → _ at F
  rw [E] at F
  exact F hA hB wb wa wt eq

private theorem centered_square_double {A B : ℕ} (hA : Odd A) (hB : Odd B)
    (wa : s2 A=7) (wb : s2 B=2) (us : s2 (A^2)=3) (vw : s2 (A*B)=2) : False := by
  obtain ⟨h,hh⟩ := odd_weight_two_form hB wb
  have ph : 0<h := by
    by_contra! hz
    have z : h=0 := by omega
    rw [z] at hh
    have O := Nat.odd_iff.mp hB
    norm_num at hh
    omega
  have W : s2 ((2^h+1)*A)=2 := by rw [add_comm (2^h) 1,←hh,mul_comm]; exact vw
  obtain ⟨j,hj,hwt⟩ := odd_binomial_weight_two ph hA W
  have prod : j*h=6 := by omega
  have lh : h≤6 := Nat.le_of_dvd (by decide) ⟨j,by rw [←prod]; ring⟩
  have lj : j≤6 := Nat.le_of_dvd (by decide) ⟨h,prod.symm⟩
  have chk : ∀ i l : Fin 7, (l:ℕ)*(i:ℕ)=6 → s2 ((alternatingQuotient i l)^2)≠3 := by
    decide +kernel
  exact chk ⟨h,by omega⟩ ⟨j,by omega⟩ prod (hj ▸ us)

private theorem three_ap_one_simple {a b c k : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hA : 1 < s2 a) (hC : s2 c=1) (hk : k=9 ∨ k=10)
    (hin : s2 a+s2 b+s2 c=k)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=k) : False := by
  have hB := three_ap_middle_heavy ha hb hc (hout.trans hin.symm)
  have u := weight_product_ge_two hA ha
  have v := weight_product_ge_two hA hb
  rw [←pow_two] at u
  have m := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
  obtain ⟨i,A,hAo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt ha)
  obtain ⟨j,B,hBo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hb)
  obtain ⟨l,C,hCo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hc)
  rw [weight_shift] at hC
  obtain rfl : C=1 := (odd_weight_one_iff hCo).mp hC
  let M := s2 ((2^j*B)^2+2*(2^i*A)*(2^l*1))
  change 0<M at m
  rw [square_weight_shift] at u
  rw [product_weight_shift] at v
  simp only [weight_shift,show s2 1=1 by decide] at hin hA hB
  have eq : s2 (A^2)+s2 (A*B)+M=s2 A := by
    rw [square_weight_shift i A,product_weight_shift i j A B,product_weight_shift j l B 1,
      square_weight_shift l 1] at hout
    change s2 (A^2)+s2 (A*B)+M+s2 (B*1)+s2 (1^2)=k at hout
    rw [mul_one,one_pow,show s2 1=1 by decide] at hout
    omega
  have wa5 : 5 ≤ s2 A := by omega
  have u3 : 3 ≤ s2 (A^2) := by
    by_contra! H
    have A3 := (odd_square_weight_two_iff hAo).mp (show s2 (A^2)=2 by omega)
    rw [A3] at wa5
    exact (by decide : ¬5 ≤ s2 3) wa5
  have wa6 : 6 ≤ s2 A := by omega
  by_cases ms : M=1
  · have E := ((square_and_cross_simple hAo hBo hCo).mp ms).2
    rw [mul_one] at E
    exact centered_square_simple hAo hBo wa6 hB (by omega) E (by omega)
  · exact centered_square_double hAo hBo (by omega) (by omega) (by omega) (by omega)

theorem three_ap_impossible {a b c k : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hk : k=9 ∨ k=10) (hin : s2 a+s2 b+s2 c=k)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=k) : False := by
  have hpa := weight_pos_of_pos ha
  have hpc := weight_pos_of_pos hc
  by_cases A : s2 a=1
  · by_cases C : s2 c=1
    · have B := three_ap_middle_heavy ha hb hc (hout.trans hin.symm)
      have P := weight_mul_of_one A b
      have R := weight_mul_of_one C b
      rw [mul_comm c b] at R
      have U := weight_pos_of_pos (show 0<a^2 by positivity)
      have M := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
      have W := weight_pos_of_pos (show 0<c^2 by positivity)
      omega
    · apply three_ap_one_simple hc hb ha (by omega) A hk (by omega)
      rw [show 2*c*a=2*a*c by ring,mul_comm c b,mul_comm b a]
      omega
  · by_cases C : s2 c=1
    · exact three_ap_one_simple ha hb hc (by omega) C hk hin hout
    · exact three_ap_heavy_ends_impossible ha hb hc (by omega) (by omega) hk hin hout

end A261593Weight

#print axioms A261593Weight.three_ap_impossible
