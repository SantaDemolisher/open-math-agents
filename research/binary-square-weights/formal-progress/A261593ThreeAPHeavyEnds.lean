import A261593ThreeAP
import A261593InverseObstructions

/-! All three-term arithmetic-progression cases with two nonsimple endpoints. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem odd_weight_two_form {n : ℕ} (ho : Odd n) (hw : s2 n=2) :
    ∃ r : ℕ, n=1+2^r := by
  have hm := Nat.odd_iff.mp ho
  have hn : 0<n := by omega
  have hr : s2 n=n%2+s2 (n/2) := by
    unfold s2
    rw [Nat.digits_def' (by decide : 1<2) hn,List.sum_cons]
  obtain ⟨r,h⟩ := (weight_one_iff _).mp (show s2 (n/2)=1 by omega)
  exact ⟨r+1,by rw [pow_succ (2:ℕ) r]; omega⟩

theorem three_ap_middle_heavy {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (he : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=s2 a+s2 b+s2 c) :
    1 < s2 b := by
  have ma := weight_pos_of_pos (show 0<a^2 by positivity)
  have mc := weight_pos_of_pos (show 0<c^2 by positivity)
  have m := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
  have bb := weight_pos_of_pos hb
  by_contra! h
  have h1 : s2 b=1 := by omega
  have H1 := weight_mul_of_one h1 a
  have H2 := weight_mul_of_one h1 c
  rw [mul_comm b a] at H1
  omega

theorem three_ap_ten_square_three_two {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hA : 1 < s2 a) (hC : 1 < s2 c) (hin : s2 a+s2 b+s2 c=10)
    (ua : s2 (a^2)=3) (zc : s2 (c^2)=2)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=10) : False := by
  have hB := three_ap_middle_heavy ha hb hc (hout.trans hin.symm)
  have ab := weight_product_ge_two hA hb
  have cb := weight_product_ge_two hC hb
  rw [mul_comm c b] at cb
  have mpos := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
  have wa : s2 (a*b)=2 := by omega
  have wb : s2 (b*c)=2 := by omega
  have wm : s2 (b^2+2*a*c)=1 := by omega
  obtain ⟨u,A,hAo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt ha)
  obtain ⟨v,B,hBo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hb)
  obtain ⟨w,C,hCo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hc)
  rw [square_weight_shift] at ua zc
  obtain rfl : C=3 := (odd_square_weight_two_iff hCo).mp zc
  simp only [weight_shift,show s2 3=2 by decide] at hin hA hB
  rw [product_weight_shift] at wa wb
  have v3 : s2 ((2^1+1)*B)=2 := by
    change s2 (3*B)=2
    simpa only [mul_comm B 3] using wb
  obtain ⟨j,hj,hwt⟩ := odd_binomial_weight_two (h:=1) (by decide) hBo v3
  have J1 : 1≤j := by omega
  have J5 : j≤5 := by omega
  have Bs : B=3 ∨ B=11 ∨ B=43 ∨ B=171 ∨ B=683 := by
    rw [hj]
    interval_cases j <;> decide +kernel
  obtain ⟨r,hr⟩ := odd_weight_two_form (hAo.mul hBo) wa
  have M := ((square_and_cross_simple hAo hBo hCo).mp wm).2
  rw [mul_comm A 3] at M
  exact endpoint_inverse_exclusion Bs hr (by omega) ua M

theorem three_ap_heavy_ends_impossible {a b c k : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hA : 1 < s2 a) (hC : 1 < s2 c) (hk : k=9 ∨ k=10)
    (hin : s2 a+s2 b+s2 c=k)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=k) : False := by
  rcases hk with rfl|rfl
  · exact three_ap_nine_heavy_ends ha hb hc hA hC hout
  have u := weight_product_ge_two hA ha
  have v := weight_product_ge_two hA hb
  have w := weight_product_ge_two hC hb
  have z := weight_product_ge_two hC hc
  rw [←pow_two] at u z
  rw [mul_comm c b] at w
  have m := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
  by_cases U : s2 (a^2)=2
  · by_cases Z : s2 (c^2)=2
    · exact three_ap_ten_both_square_two ha hb hc hin U Z hout
    · have Z3 : s2 (c^2)=3 := by omega
      apply three_ap_ten_square_three_two hc hb ha hC hA (by omega) Z3 U
      rw [show 2*c*a=2*a*c by ring,mul_comm c b,mul_comm b a]
      omega
  · exact three_ap_ten_square_three_two ha hb hc hA hC hin (by omega) (by omega) hout

end A261593Weight

#print axioms A261593Weight.odd_weight_two_form
#print axioms A261593Weight.three_ap_heavy_ends_impossible
