import A261593PolynomialWeight

/-! Coefficient weights of a list of monomials with distinct exponents. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 Polynomial

noncomputable def monomialList (L : List (ℕ×ℕ)) : ℕ[X] :=
  (L.map fun p => Polynomial.monomial p.1 p.2).sum

theorem monomialList_cons (p : ℕ×ℕ) (L : List (ℕ×ℕ)) :
    monomialList (p::L)=Polynomial.monomial p.1 p.2+monomialList L := rfl

theorem coefficientWeight_add_separate (P Q : ℕ[X])
    (sep : ∀ i, P.coeff i=0 ∨ Q.coeff i=0) :
    coefficientWeight (P+Q)=coefficientWeight P+coefficientWeight Q := by
  let n := P.natDegree+Q.natDegree+(P+Q).natDegree+1
  have z : ∀ _i : ℕ, s2 0=0 := fun _ => by decide
  unfold coefficientWeight
  rw [(P+Q).sum_over_range' z n (by dsimp [n]; omega),
    P.sum_over_range' z n (by dsimp [n]; omega),Q.sum_over_range' z n (by dsimp [n]; omega),
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coeff_add]
  rcases sep i with h|h <;> simp [h,show s2 0=0 by decide]

private theorem coeff_off_list {i : ℕ} (L : List (ℕ×ℕ)) (h : i∉L.map Prod.fst) :
    (monomialList L).coeff i=0 := by
  induction L with
  | nil => simp [monomialList]
  | cons a L ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [monomialList_cons,Polynomial.coeff_add,Polynomial.coeff_monomial,ih h.2]
    simp [h.1,Ne.symm h.1]

theorem coefficientWeight_monomialList (L : List (ℕ×ℕ)) (h : (L.map Prod.fst).Nodup) :
    coefficientWeight (monomialList L)=(L.map (fun p => s2 p.2)).sum := by
  induction L with
  | nil => simp [monomialList,coefficientWeight]
  | cons p L ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rw [monomialList_cons,coefficientWeight_add_separate,ih ht]
    · simp [coefficientWeight,show s2 0=0 by decide]
    · intro i
      by_cases he : i=p.1
      · subst i
        exact Or.inr (coeff_off_list L hn)
      · left
        simp [Polynomial.coeff_monomial,he,Ne.symm he]

end A261593Polynomial

#print axioms A261593Polynomial.coefficientWeight_monomialList
