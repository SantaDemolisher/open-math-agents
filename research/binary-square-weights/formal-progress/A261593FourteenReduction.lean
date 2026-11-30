import A261593FourteenAPBudget
import A261593FourteenHole

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight A261593Polynomial Polynomial

theorem four_support_to_odd_AP {P : ℕ[X]} (odd : Odd (P.coeff 0)) (card : P.support.card=4)
    (w : coefficientWeight P=14) (q : coefficientWeight (P^2)=14) :
    ∃ A B C D : ℕ, Odd A ∧ Odd B ∧ Odd C ∧ Odd D ∧
      s2 A+s2 B+s2 C+s2 D=14 ∧ compatible A B C D ∧ outerWeight A B C D≤10 := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,input,shape⟩ := support_fourteen_reduction odd card w q
  rcases shape with ap|hole
  · obtain ⟨A,B,C,D,oa,ob,oc,od,w,ok⟩ := ap_normal ha hb hc hd input ap
    exact ⟨A,B,C,D,oa,ob,oc,od,w,ok,outer_budget oa ob oc od ok⟩
  · exact (hole_fourteen_impossible ha hb hc hd input hole).elim

end A261593Fourteen
#print axioms A261593Fourteen.four_support_to_odd_AP
