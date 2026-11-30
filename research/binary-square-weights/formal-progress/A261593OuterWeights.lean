import A261593WeightTwoSquare
import A261593SeparatedBlocks

/-! Bounds from the unique outer products in binary-square support patterns. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem weight_shift (y e : ℕ) : s2 (2^e*y)=s2 y := by
  have h := separated_weight (x:=0) (t:=e) (y:=y) (by positivity)
  simpa [show s2 0=0 by decide] using h

theorem weight_mul_of_one {x : ℕ} (hx : s2 x=1) (y : ℕ) : s2 (x*y)=s2 y := by
  obtain ⟨e,rfl⟩ := (weight_one_iff x).mp hx
  exact weight_shift y e

private theorem product_weights {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    1 ≤ s2 (x*y) ∧ (s2 (x*y)=1 ↔ s2 x=1 ∧ s2 y=1) ∧
    (s2 x=1 → s2 (x*y)=s2 y) ∧ (s2 y=1 → s2 (x*y)=s2 x) := by
  refine ⟨?_,weight_mul_one_iff x y,fun h => weight_mul_of_one h y,?_⟩
  · have h := (weight_zero_iff (x*y)).1
    have p : 0<x*y := Nat.mul_pos hx hy
    omega
  · intro h
    simpa [mul_comm] using weight_mul_of_one h x

/-- If the six pair sums of three support slopes are distinct, the six square
coefficient weights cannot equal the input sum when it is at most ten. -/
theorem three_distinct_pair_sums_impossible {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (small : s2 a+s2 b+s2 c≤10)
    (heq : s2 (a^2)+s2 (a*b)+s2 (a*c)+s2 (b^2)+s2 (b*c)+s2 (c^2)=s2 a+s2 b+s2 c) :
    False := by
  rw [pow_two,pow_two,pow_two] at heq
  obtain ⟨laa,aa,_,_⟩ := product_weights ha ha
  obtain ⟨lab,ab,abl,abr⟩ := product_weights ha hb
  obtain ⟨lac,ac,acl,acr⟩ := product_weights ha hc
  obtain ⟨lbb,bb,_,_⟩ := product_weights hb hb
  obtain ⟨lbc,bc,bcl,bcr⟩ := product_weights hb hc
  obtain ⟨lcc,cc,_,_⟩ := product_weights hc hc
  by_cases A : s2 a=1 <;> by_cases B : s2 b=1 <;> by_cases C : s2 c=1 <;>
    simp_all only [and_self, false_and, and_false, true_and, and_true, iff_false, iff_true,
      not_false_eq_true, true_implies, false_implies] <;> omega

/-- With four input blocks, t counts the positive output coefficients other
than the four outer products. Their total weight is at least t+6. -/
theorem four_blocks_surplus {a b c d t : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (ht : 0<t)
    (hbudget : s2 (a^2)+s2 (a*b)+s2 (c*d)+s2 (d^2)+t ≤ s2 a+s2 b+s2 c+s2 d) :
    t+6 ≤ s2 a+s2 b+s2 c+s2 d := by
  rw [pow_two,pow_two] at hbudget
  obtain ⟨laa,aa,_,_⟩ := product_weights ha ha
  obtain ⟨lab,ab,abl,_⟩ := product_weights ha hb
  obtain ⟨lcd,cd,_,cdr⟩ := product_weights hc hd
  obtain ⟨ldd,dd,_,_⟩ := product_weights hd hd
  by_cases A : s2 a=1 <;> by_cases D : s2 d=1 <;>
    simp_all only [and_self, false_and, and_false, true_and, and_true, iff_false, iff_true,
      not_false_eq_true, true_implies, false_implies] <;> omega

end A261593Weight

#print axioms A261593Weight.three_distinct_pair_sums_impossible
#print axioms A261593Weight.four_blocks_surplus
