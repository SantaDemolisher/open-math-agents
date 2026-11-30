import A261593FourteenReduction
import A261593FourteenOneCentral
import A261593FourteenTwoCentral
import A261593FourteenThreeCentral

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight A261593Polynomial Polynomial

private theorem pure_end_impossible {a b c : ℕ} (oa : Odd a) (ob : Odd b) (oc : Odd c)
    (input : s2 a+s2 b+s2 c+1=14) (ok : compatible a b c 1) : False := by
  have hi := one_endpoint_large_C oa ob oc input ok
  have p : 0 < c := by have := Nat.odd_iff.mp oc; omega
  have lo := weight_pos_of_pos p
  rcases (show s2 c=1 ∨ s2 c=2 ∨ s2 c=3 by omega) with one|two|three
  · obtain rfl := (odd_weight_one_iff oc).mp one
    exact one_endpoint_one_C oa ob (by omega) ok
  · exact one_endpoint_two_C oa ob oc input ok two
  · exact one_endpoint_three_C oa ob oc input ok three

/-- A four-term natural polynomial with odd constant coefficient cannot have
both coefficient digit weights equal to fourteen. -/
theorem four_support_fourteen_impossible {P : ℕ[X]} (odd : Odd (P.coeff 0))
    (card : P.support.card=4) (input : coefficientWeight P=14) :
    coefficientWeight (P^2)≠14 := by
  intro square
  obtain ⟨a,b,c,d,oa,ob,oc,od,e,ok,_⟩ := four_support_to_odd_AP odd card input square
  have one : s2 1=1 := by decide
  by_cases D : d=1
  · subst d; exact pure_end_impossible oa ob oc (by omega) ok
  by_cases A : a=1
  · subst a; exact pure_end_impossible od oc ob (by omega) (reverse_compatible ok)
  have pa : 0 < a := by have := Nat.odd_iff.mp oa; omega
  have pd : 0 < d := by have := Nat.odd_iff.mp od; omega
  have := weight_pos_of_pos pa
  have := weight_pos_of_pos pd
  have na := (odd_weight_one_iff oa).mp
  have nd := (odd_weight_one_iff od).mp
  exact heavy_endpoints_impossible oa ob oc od (by omega) (by omega) e ok

end A261593Fourteen
#print axioms A261593Fourteen.four_support_fourteen_impossible
