import A261593FourteenPure3Reduction
import A261593SupportEnumeration

namespace A261593ThreeFourteen
open OMA.S_oeis_a261593 A261593Weight A261593Fourteen A261593Polynomial Polynomial

theorem distinct_square_weight {u v a b c : ℕ} (hu : 0 < u) (hv : u < v) (hna : v≠u*2) :
    let P := monomialList [(0,a),(u,b),(v,c)]
    coefficientWeight (P^2)=s2 (a^2)+s2 (a*b)+s2 (a*c)+s2 (b^2)+s2 (b*c)+s2 (c^2) := by
  dsimp only
  have E : (monomialList [(0,a),(u,b),(v,c)])^2=monomialList
      [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(u+u,b^2),(u+v,2*(b*c)),(v+v,c^2)] := by
    simp only [monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      ←Polynomial.C_mul_X_pow_eq_monomial,pow_add,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
    ring
  rw [E,coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,double_weight]
  omega


private theorem distinct_with_singleton {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) (wa : s2 a=1) :
    s2 a+s2 b+s2 c < s2 (a^2)+s2 (a*b)+s2 (a*c)+s2 (b^2)+s2 (b*c)+s2 (c^2) := by
  rw [pow_two a,weight_mul_of_one wa,weight_mul_of_one wa,weight_mul_of_one wa]
  have p := weight_pos_of_pos (n:=b^2) (by positivity)
  have q := weight_pos_of_pos (n:=b*c) (by positivity)
  omega

theorem three_support_pure_reduction {P : ℕ[X]} (h0 : Odd (P.coeff 0)) (hc : P.support.card=3)
    (hw : coefficientWeight P=14) (hs : coefficientWeight (P^2)=14)
    (endpoint : s2 (P.coeff 0)=1 ∨ s2 (P.coeff P.natDegree)=1) :
    ∃ C : ℕ, Odd C ∧ ((s2 C=9 ∧ s2 (C^2)=4) ∨
      ((s2 C=10 ∨ s2 C=11) ∧ (s2 (C^2)=4 ∨ s2 (C^2)=5))) := by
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
  have nz : P≠0 := by intro z; rw [z] at hc; simp at hc
  have dn : P.natDegree∈P.support := Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr nz)
  have dv := Polynomial.le_natDegree_of_ne_zero (show P.coeff v ≠ 0 from Nat.ne_of_gt hcp)
  rw [H] at dn
  simp at dn
  have ev : P.natDegree=v := by omega
  rw [ev] at endpoint
  rw [PE] at hw hs
  have Win := coefficientWeight_monomialList [(0,a),(u,b),(v,c)] (by simp [List.nodup_cons]; omega)
  change coefficientWeight (monomialList [(0,a),(u,b),(v,c)])=s2 a+(s2 b+(s2 c+0)) at Win
  have hin : s2 a+s2 b+s2 c=14 := by omega
  have ep : s2 a=1 ∨ s2 c=1 := endpoint
  by_cases He : v=u*2
  · have Q := (three_ap_polynomial_weights u a b c hu).2
    change coefficientWeight ((monomialList [(0,a),(u,b),(u*2,c)])^2)=_ at Q
    rw [←He] at Q
    have sq := Q.symm.trans hs
    rcases ep with l|r
    · obtain ⟨B,C,ob,oc,t,state⟩ := normalize_pure ha hb hcp l hin sq
      exact ⟨C,oc,pure_sparse_square ob oc state⟩
    · have rev : b^2+2*c*a=b^2+2*a*c := by ring
      have sqr : s2 (c^2)+s2 (c*b)+s2 (b^2+2*c*a)+s2 (b*a)+s2 (a^2)=14 := by
        rw [rev,mul_comm c b,mul_comm b a]; omega
      obtain ⟨B,C,ob,oc,t,state⟩ := normalize_pure hcp hb ha r (by omega) sqr
      exact ⟨C,oc,pure_sparse_square ob oc state⟩
  · have Q := distinct_square_weight (a:=a) (b:=b) (c:=c) hu hv He
    have sq := Q.symm.trans hs
    rcases ep with l|r
    · have := distinct_with_singleton (a:=a) hb hcp l
      omega
    · have E := distinct_with_singleton (a:=c) hb ha r
      rw [mul_comm c b,mul_comm c a,mul_comm b a] at E
      omega

end A261593ThreeFourteen
#print axioms A261593ThreeFourteen.three_support_pure_reduction
