import A261593FourteenCyclic
import A261593FourteenAPBudget

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

def twoGapRows : List (ℕ×ℕ) := [(3, 43691), (3, 21847), (3, 21851), (3, 21867), (3, 21931), (3, 22187), (3, 23211), (3, 27307), (5, 52429), (17, 61681), (257, 65281)] 

private theorem by_floor {A B C : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C)
    (wc : s2 C=2) {k floor : ℕ} (hk : 0<k)
    (table : ∀ i j : Fin k, floor ≤ s2 ((B^2+A*(2^(i:ℕ)+2^(j:ℕ)))%modulus k))
    (large : 14 < s2 (A^2)+s2 (A*B)+3+floor+2) : ¬compatible A B C 1 := by
  rintro ⟨u,v,z,_,budget⟩
  have m := cyclic_two hk oc wc table u
  have pA : 0<A := by have := Nat.odd_iff.mp oa; omega
  have pC : 0<C := by have := Nat.odd_iff.mp oc; omega
  have n : 0 < shiftWeight A (B*C) v := by unfold shiftWeight; apply weight_pos_of_pos; positivity
  have r : 0 < shiftWeight (C^2) B z := by unfold shiftWeight; apply weight_pos_of_pos; positivity
  simp only [outerWeight,mixedWeight,mul_one,one_pow,show s2 1=1 by decide,wc] at budget
  omega

set_option maxRecDepth 6000 in
private theorem tab0 (i : Fin 18) : ∀ j : Fin 18, 6 ≤ s2 ((43691^2+3*(2^(i:ℕ)+2^(j:ℕ)))%modulus 18) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem tab1 (i : Fin 17) : ∀ j : Fin 17, 5 ≤ s2 ((21847^2+3*(2^(i:ℕ)+2^(j:ℕ)))%modulus 17) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem tab2 (i : Fin 18) : ∀ j : Fin 18, 5 ≤ s2 ((21851^2+3*(2^(i:ℕ)+2^(j:ℕ)))%modulus 18) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem tab3 (i : Fin 16) : ∀ j : Fin 16, 5 ≤ s2 ((21867^2+3*(2^(i:ℕ)+2^(j:ℕ)))%modulus 16) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem tab4 (i : Fin 22) : ∀ j : Fin 22, 5 ≤ s2 ((21931^2+3*(2^(i:ℕ)+2^(j:ℕ)))%modulus 22) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem tab5 (i : Fin 17) : ∀ j : Fin 17, 5 ≤ s2 ((22187^2+3*(2^(i:ℕ)+2^(j:ℕ)))%modulus 17) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem tab6 (i : Fin 15) : ∀ j : Fin 15, 5 ≤ s2 ((23211^2+3*(2^(i:ℕ)+2^(j:ℕ)))%modulus 15) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem tab7 (i : Fin 18) : ∀ j : Fin 18, 5 ≤ s2 ((27307^2+3*(2^(i:ℕ)+2^(j:ℕ)))%modulus 18) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem tab8 (i : Fin 20) : ∀ j : Fin 20, 5 ≤ s2 ((52429^2+5*(2^(i:ℕ)+2^(j:ℕ)))%modulus 20) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem tab9 (i : Fin 16) : ∀ j : Fin 16, 5 ≤ s2 ((61681^2+17*(2^(i:ℕ)+2^(j:ℕ)))%modulus 16) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem tab10 (i : Fin 20) : ∀ j : Fin 20, 5 ≤ s2 ((65281^2+257*(2^(i:ℕ)+2^(j:ℕ)))%modulus 20) := by
  fin_cases i <;> decide +kernel

theorem two_gap_budget {A B C : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C)
    (wc : s2 C=2) (mem : (A,B)∈twoGapRows) : ¬compatible A B C 1 := by
  simp only [twoGapRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact by_floor oa ob oc wc (by decide) tab0 (by decide)
  · exact by_floor oa ob oc wc (by decide) tab1 (by decide)
  · exact by_floor oa ob oc wc (by decide) tab2 (by decide)
  · exact by_floor oa ob oc wc (by decide) tab3 (by decide)
  · exact by_floor oa ob oc wc (by decide) tab4 (by decide)
  · exact by_floor oa ob oc wc (by decide) tab5 (by decide)
  · exact by_floor oa ob oc wc (by decide) tab6 (by decide)
  · exact by_floor oa ob oc wc (by decide) tab7 (by decide)
  · exact by_floor oa ob oc wc (by decide) tab8 (by decide)
  · exact by_floor oa ob oc wc (by decide) tab9 (by decide)
  · exact by_floor oa ob oc wc (by decide) tab10 (by decide)

end A261593Fourteen
#print axioms A261593Fourteen.two_gap_budget
