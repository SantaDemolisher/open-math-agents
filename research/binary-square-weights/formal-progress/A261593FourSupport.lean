import A261593FourOuterBudget
import A261593SupportEnumeration

/-! Polynomial-level exclusion of every four-element support for k=9 and k=10. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial

theorem four_support_impossible {P : ℕ[X]} {k : ℕ} (h0 : Odd (P.coeff 0))
    (hc : P.support.card=4) (hk : k=9 ∨ k=10) (hw : coefficientWeight P=k)
    (hs : coefficientWeight (P^2)=k) : False := by
  have zp := Nat.odd_iff.mp h0
  have hz : 0∈P.support := Polynomial.mem_support_iff.mpr (by omega)
  obtain ⟨u,v,w,hu,hv,hw',H⟩ := support_4_ordered P.support hc hz
  let a := P.coeff 0
  let b := P.coeff u
  let c := P.coeff v
  let d := P.coeff w
  have ha : 0 < a := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp hz)
  have hb : 0 < b := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp (show u∈P.support by rw [H]; simp))
  have hcp : 0 < c := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp (show v∈P.support by rw [H]; simp))
  have hd : 0 < d := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp (show w∈P.support by rw [H]; simp))
  have PE : P=fourMonomials u v w a b c d := by
    simpa only [fourMonomials,List.map_cons,List.map_nil,a,b,c,d] using polynomial_of_support_list P
      [0,u,v,w] (by simp [List.nodup_cons]; omega) H.symm
  rw [PE] at hw hs
  have Win := coefficientWeight_monomialList [(0,a),(u,b),(v,c),(w,d)] (by simp [List.nodup_cons]; omega)
  change coefficientWeight (fourMonomials u v w a b c d)=s2 a+(s2 b+(s2 c+(s2 d+0))) at Win
  have hin : s2 a+s2 b+s2 c+s2 d=k := by omega
  have bd := four_outer_budget hu hv hw' ha hb hcp hd hin hs
  rcases four_support_shapes hu hv hw' (by omega) with ⟨e,f⟩|⟨e,f⟩|⟨e,f,g⟩
  · have eq : four_ap_polynomial u a b c d=fourMonomials u v w a b c d := by
      simp only [four_ap_polynomial,fourMonomials,show u*2=v by omega,show u*3=w by omega]
    have Q := (four_ap_polynomial_weights u a b c d hu).2
    rw [eq] at Q
    exact four_ap_impossible ha hb hcp hd hk hin (Q.symm.trans hs)
  · have eq : four_hole_polynomial u a b c d=fourMonomials u v w a b c d := by
      simp only [four_hole_polynomial,fourMonomials,show u*2=v by omega,show u*4=w by omega]
    have Q := (four_hole_polynomial_weights u a b c d hu).2
    rw [eq] at Q
    exact four_hole_impossible ha hb hcp hd (by omega) hin (Q.symm.trans hs)
  · let s := v-u
    have eq : four_hole_reflected_polynomial s d c b a=fourMonomials u v w a b c d := by
      simp only [four_hole_reflected_polynomial,fourMonomials,
        show s*2=u by dsimp [s]; omega,show s*3=v by dsimp [s]; omega,show s*4=w by dsimp [s]; omega,
        monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      ac_rfl
    have Q := (four_hole_reflected_polynomial_weights s d c b a (by dsimp [s]; omega)).2
    rw [eq] at Q
    exact four_hole_impossible hd hcp hb ha (by omega) (by omega) (Q.symm.trans hs)

end A261593Polynomial

#print axioms A261593Polynomial.four_support_impossible
