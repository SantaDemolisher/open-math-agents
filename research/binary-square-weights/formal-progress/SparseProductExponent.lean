import A261593ProductSeed
import A261593AlternatingQuotient
import A261593OuterWeights

namespace FourteenTwoBlocks
open A261593Weight A261593Product OMA.S_oeis_a261593

/-- If two nontrivial odd factors have a two-bit product, the high exponent
is bounded in terms of their individual binary weights. -/
theorem product_exponent {a b r : ℕ} (oa : Odd a) (ob : Odd b)
    (na : 1<a) (nb : 1<b) (eqn : a*b=1+2^r) :
    r+5 ≤ s2 a*s2 b+s2 a+s2 b := by
  obtain ⟨s,A,B,sp,sb,ea,eb⟩ := bounded_seed oa ob na nb eqn
  let h := 2^(s+1)*A
  let v := b-1
  have ev : b=1+v := by dsimp [v]; omega
  have dv := weight_pred_of_odd ob
  change s2 v+1=s2 b at dv
  have sx : 1<(2:ℕ)^s := Nat.one_lt_two_pow (by omega)
  have sm : 1+2^s<2^(s+1) := by rw [pow_succ]; omega
  have lo : s2 (1+2^s)=2 := by
    simpa only [mul_one,show s2 1=1 by decide] using separated_weight (y:=1) sx
  have wh : s2 h+2=s2 a := by
    dsimp [h]
    rw [ea,separated_weight sm,lo,weight_shift]
    omega
  let z := h*b+(2^s*v+v)
  have power : z+2^s=2^r := by
    have e : a*b = 1+(z+2^s) := by
      calc
        a*b = (1+2^s+h)*b := by rw [ea]
        _ = 1+(z+2^s) := by dsimp [z]; rw [ev]; ring
    omega
  have comp := complement_weight_equation (Nat.two_pow_pos s) power
  rw [mersenne_weight] at comp
  have h₁ := weight_add_le (h*b) (2^s*v+v)
  have h₂ := weight_add_le (2^s*v) v
  have h₃ := weight_mul_le h b
  rw [weight_shift] at h₂
  change s2 z ≤ _ at h₁
  have factor : s2 a*s2 b=(s2 h+2)*s2 b := by rw [wh]
  nlinarith only [comp,h₁,h₂,h₃,factor,sb,dv]

theorem weight_fourteen_product_exponent {a b r : ℕ} (oa : Odd a) (ob : Odd b)
    (na : 1<a) (nb : 1<b) (eqn : a*b=1+2^r) (w : s2 a+s2 b=14) : r≤58 := by
  have h := product_exponent oa ob na nb eqn
  have bound : s2 a*s2 b≤49 := by nlinarith [sq_nonneg ((s2 a : ℤ) - s2 b)]
  omega

end FourteenTwoBlocks
#print axioms FourteenTwoBlocks.product_exponent
