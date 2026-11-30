import A261593FourBlockCore

/-! Consecutive and one-hole four-term support exclusions at k=9,10. -/

namespace A261593Weight

open OMA.S_oeis_a261593

def fourAPWeight (a b c d : ℕ) : ℕ :=
  s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (a*d+b*c)+s2 (c^2+2*b*d)+s2 (c*d)+s2 (d^2)

private theorem four_reverse (a b c d : ℕ) : fourAPWeight d c b a=fourAPWeight a b c d := by
  unfold fourAPWeight
  rw [mul_comm d c,mul_comm b a,show 2*d*b=2*b*d by ring,
    show d*a+c*b=a*d+b*c by ring,show 2*c*a=2*a*c by ring]
  omega

private theorem four_left_heavy {a b c d k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : 1 < s2 a) (hD : s2 d=1) (hk : k=9 ∨ k=10)
    (hin : s2 a+s2 b+s2 c+s2 d=k) (hout : fourAPWeight a b c d=k) : False := by
  obtain ⟨i,A,hAo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt ha)
  obtain ⟨j,B,hBo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hb)
  obtain ⟨l,C,hCo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hc)
  obtain ⟨q,D,hDo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hd)
  rw [weight_shift] at hD
  obtain rfl : D=1 := (odd_weight_one_iff hDo).mp hD
  let m := s2 ((2^j*B)^2+2*(2^i*A)*(2^l*C))
  let n := s2 ((2^i*A)*(2^q*1)+(2^j*B)*(2^l*C))
  let p := s2 ((2^l*C)^2+2*(2^j*B)*(2^q*1))
  have hpA : 0 < A := by have H := Nat.odd_iff.mp hAo; omega
  have hpB : 0 < B := by have H := Nat.odd_iff.mp hBo; omega
  have hpC : 0 < C := by have H := Nat.odd_iff.mp hCo; omega
  have pm : 0 < m := weight_pos_of_pos (by positivity)
  have pn : 0 < n := weight_pos_of_pos (by positivity)
  have pp : 0 < p := weight_pos_of_pos (by positivity)
  have M : m=1 → s2 (B^2+A*C)=1 := fun h => ((square_and_cross_simple hAo hBo hCo).mp h).2
  have P : p=1 → s2 (C^2+B)=1 := by
    intro h
    simpa only [mul_one] using ((square_and_cross_simple hBo hCo hDo).mp h).2
  have N : n=1 → s2 (A+B*C)=1 := by
    intro h
    have E : (2^i*A)*(2^q*1)+(2^j*B)*(2^l*C)=2^(i+q)*A+2^(j+l)*(B*C) := by
      rw [pow_add,pow_add]; ring
    dsimp only [n] at h
    rw [E] at h
    exact ((simple_sum_odd_parts hAo (hBo.mul hCo)).mp h).2
  have hsum : s2 (A^2)+s2 (A*B)+m+n+p+s2 C+1=k := by
    change s2 ((2^i*A)^2)+s2 ((2^i*A)*(2^j*B))+m+n+p+s2 ((2^l*C)*(2^q*1))+s2 ((2^q*1)^2)=k at hout
    rw [square_weight_shift i A,product_weight_shift i j A B,product_weight_shift l q C 1,
      square_weight_shift q 1] at hout
    simpa only [mul_one,one_pow,show s2 1=1 by decide] using hout
  simp only [weight_shift,show s2 1=1 by decide] at hin hA
  exact four_block_core hAo hBo hCo hA pm pn pp M N P hk hin hsum

theorem four_ap_impossible {a b c d k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hk : k=9 ∨ k=10)
    (hin : s2 a+s2 b+s2 c+s2 d=k) (hout : fourAPWeight a b c d=k) : False := by
  have Apos := weight_pos_of_pos ha
  have Dpos := weight_pos_of_pos hd
  have M := weight_pos_of_pos (show 0 < b^2+2*a*c by positivity)
  have N := weight_pos_of_pos (show 0 < a*d+b*c by positivity)
  have P := weight_pos_of_pos (show 0 < c^2+2*b*d by positivity)
  by_cases A : s2 a=1
  · by_cases D : s2 d=1
    · have U := weight_mul_of_one A a
      have V := weight_mul_of_one A b
      have W := weight_mul_of_one D c
      have Z := weight_mul_of_one D d
      rw [←pow_two] at U Z
      rw [mul_comm d c] at W
      unfold fourAPWeight at hout
      omega
    · exact four_left_heavy hd hc hb ha (by omega) A hk (by omega) ((four_reverse a b c d).trans hout)
  · by_cases D : s2 d=1
    · exact four_left_heavy ha hb hc hd (by omega) D hk hin hout
    · have UA := weight_product_ge_two (show 1 < s2 a by omega) ha
      have VA := weight_product_ge_two (show 1 < s2 a by omega) hb
      have WD := weight_product_ge_two (show 1 < s2 d by omega) hc
      have ZD := weight_product_ge_two (show 1 < s2 d by omega) hd
      rw [←pow_two] at UA ZD
      rw [mul_comm d c] at WD
      unfold fourAPWeight at hout
      omega

def fourHoleWeight (a b c d : ℕ) : ℕ :=
  s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2+2*a*d)+s2 (b*d)+s2 (c*d)+s2 (d^2)

theorem four_hole_impossible {a b c d k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hk : k ≤ 10)
    (hin : s2 a+s2 b+s2 c+s2 d=k) (hout : fourHoleWeight a b c d=k) : False := by
  unfold fourHoleWeight at hout
  have U := weight_pos_of_pos (show 0 < a^2 by positivity)
  have V := weight_pos_of_pos (show 0 < a*b by positivity)
  have M := weight_pos_of_pos (show 0 < b^2+2*a*c by positivity)
  have N := weight_pos_of_pos (show 0 < b*c by positivity)
  have P := weight_pos_of_pos (show 0 < c^2+2*a*d by positivity)
  have R := weight_pos_of_pos (show 0 < b*d by positivity)
  have S := weight_pos_of_pos (show 0 < c*d by positivity)
  have T := weight_pos_of_pos (show 0 < d^2 by positivity)
  have Bpos := weight_pos_of_pos hb
  have Dpos := weight_pos_of_pos hd
  have B : s2 b=1 := by
    by_contra h
    have ne : 1 < s2 b := by omega
    have Q := weight_product_ge_two ne ha
    rw [mul_comm b a] at Q
    have H := weight_product_ge_two ne hc
    have J := weight_product_ge_two ne hd
    omega
  have D : s2 d=1 := by
    by_contra h
    have ne : 1 < s2 d := by omega
    have Q := weight_product_ge_two ne hb
    rw [mul_comm d b] at Q
    have H := weight_product_ge_two ne hc
    rw [mul_comm d c] at H
    have J := weight_product_ge_two ne hd
    rw [←pow_two] at J
    omega
  have QA := weight_mul_of_one B a
  have QC := weight_mul_of_one B c
  rw [mul_comm b a] at QA
  omega

end A261593Weight

#print axioms A261593Weight.four_ap_impossible
#print axioms A261593Weight.four_hole_impossible
