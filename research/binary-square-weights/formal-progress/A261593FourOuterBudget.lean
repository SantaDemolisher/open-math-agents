import A261593PolynomialPatterns
import A261593SupportBound
import A261593SlopeShapes

/-! Four arbitrary positive coefficients force a square sumset of at most k−2. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial
open scoped Pointwise

theorem list_sumset (L : List ℕ) : supportSums L=L.toFinset+L.toFinset := by
  ext n
  constructor
  · intro h
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hb
    exact Finset.mem_add.mpr ⟨a,List.mem_toFinset.mpr ha,b,List.mem_toFinset.mpr hb,he⟩
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp h
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,List.mem_toFinset.mp ha,
      List.mem_map.mpr ⟨b,List.mem_toFinset.mp hb,rfl⟩⟩)

theorem coeff_monomialList (L : List (ℕ×ℕ)) (n : ℕ) : (monomialList L).coeff n=
    (L.map (fun p => if p.1=n then p.2 else 0)).sum := by
  induction L with
  | nil => simp [monomialList]
  | cons a L ih => simp [monomialList_cons,Polynomial.coeff_monomial,ih]

noncomputable def fourMonomials (u v w a b c d : ℕ) := monomialList [(0,a),(u,b),(v,c),(w,d)]

private noncomputable def rawFourSquare (u v w a b c d : ℕ) := monomialList [
  (0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)),(u+u,b^2),(u+v,2*(b*c)),
  (u+w,2*(b*d)),(v+v,c^2),(v+w,2*(c*d)),(w+w,d^2)]

private theorem raw_square (u v w a b c d : ℕ) :
    (fourMonomials u v w a b c d)^2=rawFourSquare u v w a b c d := by
  simp only [fourMonomials,rawFourSquare,monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    ←Polynomial.C_mul_X_pow_eq_monomial,pow_add,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
  ring

private theorem four_outer_coeffs {u v w : ℕ} (h0 : 0<u) (h1 : u<v) (h2 : v<w) (a b c d : ℕ) :
    let Q := (fourMonomials u v w a b c d)^2
    Q.coeff 0=a^2 ∧ Q.coeff u=2*(a*b) ∧ Q.coeff (v+w)=2*(c*d) ∧ Q.coeff (w+w)=d^2 := by
  dsimp only
  rw [raw_square]
  simp only [rawFourSquare,coeff_monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp (disch := omega) only [if_pos,if_neg,if_true,add_zero,zero_add] <;> simp

theorem four_outer_budget {u v w a b c d k : ℕ} (h0 : 0<u) (h1 : u<v) (h2 : v<w)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hin : s2 a+s2 b+s2 c+s2 d=k) (hout : coefficientWeight ((fourMonomials u v w a b c d)^2)=k) :
    (supportSums [0,u,v,w]).card+2≤k := by
  let P := fourMonomials u v w a b c d
  let S := ( [0,u,v,w] : List ℕ).toFinset
  have sp : P.support=S := by
    ext j
    rw [Polynomial.mem_support_iff]
    simp only [P,fourMonomials,coeff_monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    simp [S]
    omega
  have sq : (P^2).support=supportSums [0,u,v,w] := by rw [square_support,sp,list_sumset]
  let T : Finset ℕ := {0,u,v+w,w+w}
  obtain ⟨e0,e1,e2,e3⟩ := four_outer_coeffs h0 h1 h2 a b c d
  change (P^2).coeff 0=a^2 at e0
  change (P^2).coeff u=2*(a*b) at e1
  change (P^2).coeff (v+w)=2*(c*d) at e2
  change (P^2).coeff (w+w)=d^2 at e3
  have sub : T⊆(P^2).support := by
    intro i hi
    apply Polynomial.mem_support_iff.mpr
    simp [T] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · rw [e0]; positivity
    · rw [e1]; positivity
    · rw [e2]; positivity
    · rw [e3]; positivity
  have n0 : (0:ℕ)∉({u,v+w,w+w} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have n1 : u∉({v+w,w+w} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have n2 : v+w∉({w+w} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have tcard : T.card=4 := by
    dsimp only [T]
    rw [Finset.card_insert_of_notMem n0,Finset.card_insert_of_notMem n1,Finset.card_insert_of_notMem n2,
      Finset.card_singleton]
  have budget := coefficient_budget (P^2) T sub
  have Ts : (∑ i ∈ T,s2 ((P^2).coeff i))=s2 (a^2)+s2 (a*b)+s2 (c*d)+s2 (d^2) := by
    dsimp only [T]
    rw [Finset.sum_insert n0,Finset.sum_insert n1,Finset.sum_insert n2,Finset.sum_singleton,
      e0,e1,e2,e3,double_weight,double_weight]
    omega
  rw [Ts,tcard,sq] at budget
  have hCard : 4=S.card := by
    simp [S,Finset.card_insert_of_notMem,show 0≠u by omega,show 0≠v by omega,show 0≠w by omega,
      show u≠v by omega,show u≠w by omega,show v≠w by omega]
  have L := sumset_card_lower S (show 0∈S by simp [S])
  rw [←hCard] at L
  change 2*4-1≤(S+S).card at L
  have eqSet : S+S=supportSums [0,u,v,w] := (list_sumset _).symm
  rw [eqSet] at L
  change coefficientWeight (P^2)=k at hout
  have Q := four_blocks_surplus ha hb hc hd
    (t:=(supportSums [0,u,v,w]).card-4) (by omega) (by omega)
  omega

end A261593Polynomial

#print axioms A261593Polynomial.four_outer_budget
