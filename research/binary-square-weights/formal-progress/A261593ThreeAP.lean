import A261593PowerSums
import A261593AlternatingQuotient

/-! Arithmetic-progression support with two nonsimple end coefficients. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem weight_pos_of_pos {n : ℕ} (hn : 0<n) : 0 < s2 n := by
  have H := (weight_zero_iff n).mp
  omega

theorem weight_product_ge_two {a b : ℕ} (ha : 1 < s2 a) (hb : 0<b) : 2 ≤ s2 (a*b) := by
  have pa : 0<a := by
    by_contra! h
    obtain rfl : a=0 := by omega
    contradiction
  have P := weight_pos_of_pos (Nat.mul_pos pa hb)
  have H := (weight_mul_one_iff a b).mp
  omega

theorem square_weight_shift (u a : ℕ) : s2 ((2^u*a)^2)=s2 (a^2) := by
  rw [mul_pow,←pow_mul,weight_shift]

theorem product_weight_shift (u v a b : ℕ) :
    s2 ((2^u*a)*(2^v*b))=s2 (a*b) := by
  rw [show (2^u*a)*(2^v*b)=2^(u+v)*(a*b) by rw [pow_add]; ring,weight_shift]

theorem three_ap_nine_heavy_ends {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hA : 1 < s2 a) (hC : 1 < s2 c)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=9) : False := by
  have u := weight_product_ge_two (b:=a) hA ha
  have v := weight_product_ge_two hA hb
  have w := weight_product_ge_two hC hb
  have z := weight_product_ge_two (b:=c) hC hc
  rw [←pow_two] at u z
  rw [mul_comm c b] at w
  have mid := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
  have ua : s2 (a^2)=2 := by omega
  have zc : s2 (c^2)=2 := by omega
  have m1 : s2 (b^2+2*a*c)=1 := by omega
  obtain ⟨i,A,hAo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt ha)
  obtain ⟨j,B,hBo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hb)
  obtain ⟨k,C,hCo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hc)
  rw [square_weight_shift] at ua zc
  have A3 := (odd_square_weight_two_iff hAo).1 ua
  have C3 := (odd_square_weight_two_iff hCo).1 zc
  have M := ((square_and_cross_simple hAo hBo hCo).mp m1).2
  rw [A3,C3] at M
  exact odd_square_plus_nine hBo M

private theorem shift_683_nine (x y : ℕ) : s2 (2^x*683^2+2^y*9)≠2 := by
  by_cases h : x≤y
  · let d := y-x
    have e : y=x+d := by dsimp [d]; omega
    rw [e,pow_add,show 2^x*683^2+(2^x*2^d)*9=2^x*(683^2+2^d*9) by ring,weight_shift]
    by_cases hd : 19≤d
    · have P := Nat.pow_le_pow_right (by decide : 0<2) hd
      rw [separated_weight (show 683^2<2^d by omega)]
      decide
    · interval_cases d <;> decide +kernel
  · let d := x-y
    have e : x=y+d := by dsimp [d]; omega
    rw [e,pow_add,show (2^y*2^d)*683^2+2^y*9=2^y*(9+2^d*683^2) by ring,weight_shift]
    by_cases hd : 4≤d
    · have P := Nat.pow_le_pow_right (by decide : 0<2) hd
      rw [separated_weight (show 9<2^d by omega)]
      decide
    · interval_cases d <;> decide +kernel

theorem three_ap_ten_both_square_two {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hin : s2 a+s2 b+s2 c=10) (ua : s2 (a^2)=2) (zc : s2 (c^2)=2)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=10) : False := by
  obtain ⟨i,A,hAo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt ha)
  obtain ⟨j,B,hBo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hb)
  obtain ⟨k,C,hCo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hc)
  rw [square_weight_shift] at ua zc
  obtain rfl : A=3 := (odd_square_weight_two_iff hAo).mp ua
  obtain rfl : C=3 := (odd_square_weight_two_iff hCo).mp zc
  simp only [weight_shift] at hin
  simp only [square_weight_shift,product_weight_shift,show s2 (3^2)=2 by decide,
    mul_comm B 3] at hout
  have u3 : s2 3=2 := by decide
  have bpos : 0<B := by have H := Nat.odd_iff.mp hBo; omega
  have v := weight_product_ge_two (show 1 < s2 3 by decide) bpos
  have mpos := weight_pos_of_pos (show 0<(2^j*B)^2+2*(2^i*3)*(2^k*3) by positivity)
  have vw : s2 ((2^1+1)*B)=2 := by change s2 (3*B)=2; omega
  obtain ⟨l,hle,hlw⟩ := odd_binomial_weight_two (h:=1) (by decide) hBo vw
  have hl : l=5 := by omega
  have BB : B=683 := by rw [hle,hl]; decide
  rw [BB] at hout
  have E : (2^j*683)^2+2*(2^i*3)*(2^k*3)=2^(j+j)*683^2+2^(i+k+1)*9 := by
    rw [pow_add (2:ℕ) j j,pow_succ (2:ℕ) (i+k),pow_add (2:ℕ) i k]
    ring
  rw [E] at hout
  have V : s2 (3*683)=2 := by decide +kernel
  have H := shift_683_nine (j+j) (i+k+1)
  omega

end A261593Weight

#print axioms A261593Weight.three_ap_nine_heavy_ends
#print axioms A261593Weight.three_ap_ten_both_square_two
