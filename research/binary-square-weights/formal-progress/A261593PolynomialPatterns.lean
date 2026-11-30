import A261593MonomialList
import A261593FourBlocks
import A261593ThreeAPComplete

namespace A261593Polynomial
open OMA.S_oeis_a261593 A261593Weight Polynomial

theorem polynomial_of_support_list (P : ℕ[X]) (L : List ℕ) (hn : L.Nodup)
    (hs : L.toFinset=P.support) : P=monomialList (L.map fun i => (i,P.coeff i)) := by
  calc
    P = ∑ i ∈ P.support, Polynomial.monomial i (P.coeff i) := P.as_sum_support
    _ = _ := by rw [←hs,List.sum_toFinset _ hn]; simp [monomialList,List.map_map,Function.comp_def]

noncomputable def four_ap_polynomial (s a b c d : ℕ) : ℕ[X] := monomialList [(0,a), (s,b), (s*2,c), (s*3,d)]

theorem four_ap_polynomial_weights (s a b c d : ℕ) (hs : 0 < s) :
    coefficientWeight (four_ap_polynomial s a b c d)=s2 a+s2 b+s2 c+s2 d ∧
    coefficientWeight ((four_ap_polynomial s a b c d)^2)=fourAPWeight a b c d := by
  have square : (four_ap_polynomial s a b c d)^2=monomialList [(0,a^2), (s,2*(a*b)), (s*2,b^2+2*a*c), (s*3,2*(a*d+b*c)), (s*4,c^2+2*b*d), (s*5,2*(c*d)), (s*6,d^2)] := by
    simp only [four_ap_polynomial,monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      ←Polynomial.C_mul_X_pow_eq_monomial,pow_mul,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  constructor
  · rw [four_ap_polynomial,coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  · rw [square,coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,double_weight,fourAPWeight,fourHoleWeight]
    omega

noncomputable def four_hole_polynomial (s a b c d : ℕ) : ℕ[X] := monomialList [(0,a), (s,b), (s*2,c), (s*4,d)]

theorem four_hole_polynomial_weights (s a b c d : ℕ) (hs : 0 < s) :
    coefficientWeight (four_hole_polynomial s a b c d)=s2 a+s2 b+s2 c+s2 d ∧
    coefficientWeight ((four_hole_polynomial s a b c d)^2)=fourHoleWeight a b c d := by
  have square : (four_hole_polynomial s a b c d)^2=monomialList [(0,a^2), (s,2*(a*b)), (s*2,b^2+2*a*c), (s*3,2*(b*c)), (s*4,c^2+2*a*d), (s*5,2*(b*d)), (s*6,2*(c*d)), (s*8,d^2)] := by
    simp only [four_hole_polynomial,monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      ←Polynomial.C_mul_X_pow_eq_monomial,pow_mul,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  constructor
  · rw [four_hole_polynomial,coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  · rw [square,coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,double_weight,fourAPWeight,fourHoleWeight]
    omega

noncomputable def four_hole_reflected_polynomial (s a b c d : ℕ) : ℕ[X] := monomialList [(s*4,a), (s*3,b), (s*2,c), (0,d)]

theorem four_hole_reflected_polynomial_weights (s a b c d : ℕ) (hs : 0 < s) :
    coefficientWeight (four_hole_reflected_polynomial s a b c d)=s2 a+s2 b+s2 c+s2 d ∧
    coefficientWeight ((four_hole_reflected_polynomial s a b c d)^2)=fourHoleWeight a b c d := by
  have square : (four_hole_reflected_polynomial s a b c d)^2=monomialList [(s*8,a^2), (s*7,2*(a*b)), (s*6,b^2+2*a*c), (s*5,2*(b*c)), (s*4,c^2+2*a*d), (s*3,2*(b*d)), (s*2,2*(c*d)), (0,d^2)] := by
    simp only [four_hole_reflected_polynomial,monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      ←Polynomial.C_mul_X_pow_eq_monomial,pow_mul,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  constructor
  · rw [four_hole_reflected_polynomial,coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  · rw [square,coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,double_weight,fourAPWeight,fourHoleWeight]
    omega

noncomputable def three_ap_polynomial (s a b c : ℕ) : ℕ[X] := monomialList [(0,a), (s,b), (s*2,c)]

theorem three_ap_polynomial_weights (s a b c : ℕ) (hs : 0 < s) :
    coefficientWeight (three_ap_polynomial s a b c)=s2 a+s2 b+s2 c ∧
    coefficientWeight ((three_ap_polynomial s a b c)^2)=s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2) := by
  have square : (three_ap_polynomial s a b c)^2=monomialList [(0,a^2), (s,2*(a*b)), (s*2,b^2+2*a*c), (s*3,2*(b*c)), (s*4,c^2)] := by
    simp only [three_ap_polynomial,monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      ←Polynomial.C_mul_X_pow_eq_monomial,pow_mul,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  constructor
  · rw [three_ap_polynomial,coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  · rw [square,coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,double_weight,fourAPWeight,fourHoleWeight]
    omega

end A261593Polynomial

#print axioms A261593Polynomial.four_ap_polynomial_weights
#print axioms A261593Polynomial.four_hole_polynomial_weights
#print axioms A261593Polynomial.four_hole_reflected_polynomial_weights
#print axioms A261593Polynomial.three_ap_polynomial_weights
