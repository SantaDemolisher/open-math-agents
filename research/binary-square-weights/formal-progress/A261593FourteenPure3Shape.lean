import A261593FourteenPure3Polynomial
import A261593FourteenPure3NonAP

namespace A261593ThreeFourteen
open OMA.S_oeis_a261593 A261593Weight A261593Polynomial Polynomial

/-- The three support exponents of any equal-weight-fourteen witness must be
an arithmetic progression beginning at zero. -/
theorem three_support_forces_ap {P : ℕ[X]} (h0 : Odd (P.coeff 0)) (hc : P.support.card=3)
    (hw : coefficientWeight P=14) (hs : coefficientWeight (P^2)=14) :
    ∃ u : ℕ, 0<u ∧ P.support={0,u,u*2} := by
  have zp := Nat.odd_iff.mp h0
  have hz : 0∈P.support := Polynomial.mem_support_iff.mpr (by omega)
  obtain ⟨u,v,hu,hv,H⟩ := support_3_ordered P.support hc hz
  let a := P.coeff 0
  let b := P.coeff u
  let c := P.coeff v
  have ha : 0 < a := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp hz)
  have hb : 0 < b := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp (show u∈P.support by rw [H]; simp))
  have hcp : 0 < c := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp (show v∈P.support by rw [H]; simp))
  have PE : P=monomialList [(0,a),(u,b),(v,c)] := by
    simpa only [List.map_cons,List.map_nil,a,b,c] using polynomial_of_support_list P
      [0,u,v] (by simp [List.nodup_cons]; omega) H.symm
  rw [PE] at hw hs
  have Win := coefficientWeight_monomialList [(0,a),(u,b),(v,c)] (by simp [List.nodup_cons]; omega)
  change coefficientWeight (monomialList [(0,a),(u,b),(v,c)])=s2 a+(s2 b+(s2 c+0)) at Win
  have hin : s2 a+s2 b+s2 c=14 := by omega
  by_cases He : v=u*2
  · exact ⟨u,hu,by simpa [He] using H⟩
  · have Q := distinct_square_weight (a:=a) (b:=b) (c:=c) hu hv He
    exact (three_distinct_fourteen ha hb hcp hin (Q.symm.trans hs)).elim

end A261593ThreeFourteen
#print axioms A261593ThreeFourteen.three_support_forces_ap
