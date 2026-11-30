import A261593PolynomialWeight
import A261593ThreeAP
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Cardinality bounds on the support and square support of a polynomial witness. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial
open scoped Pointwise

theorem add_mem_square_support {P : ℕ[X]} {i j : ℕ} (hi : i∈P.support) (hj : j∈P.support) :
    i+j∈(P^2).support := by
  apply Polynomial.mem_support_iff.mpr
  rw [pow_two,Polynomial.coeff_mul]
  have Q := Finset.single_le_sum (f:=fun ij : ℕ×ℕ => P.coeff ij.1*P.coeff ij.2)
    (fun ij _ => Nat.zero_le _) (show (i,j)∈Finset.HasAntidiagonal.antidiagonal (i+j) from Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  have A := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp hi)
  have B := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp hj)
  exact Nat.ne_of_gt ((Nat.mul_pos A B).trans_le Q)

theorem square_support (P : ℕ[X]) : (P^2).support=P.support+P.support := by
  ext n
  constructor
  · intro hn
    by_contra bad
    apply Polynomial.mem_support_iff.mp hn
    rw [pow_two,Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hij
    by_cases h : i∈P.support
    · have H : j∉P.support := fun hj => bad (Finset.mem_add.mpr ⟨i,h,j,hj,Finset.HasAntidiagonal.mem_antidiagonal.mp hij⟩)
      simp [Polynomial.notMem_support_iff.mp H]
    · simp [Polynomial.notMem_support_iff.mp h]
  · rintro h
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp h
    exact add_mem_square_support hi hj

theorem subset_weight_bound (P : ℕ[X]) (S : Finset ℕ) (hs : S⊆P.support) :
    S.card≤∑ i ∈ S, s2 (P.coeff i) := by
  calc
    S.card = ∑ _i ∈ S, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      weight_pos_of_pos (Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp (hs hi)))

theorem coefficient_budget (P : ℕ[X]) (S : Finset ℕ) (hs : S⊆P.support) :
    (∑ i ∈ S, s2 (P.coeff i))+(P.support.card-S.card)≤coefficientWeight P := by
  have H := subset_weight_bound P (P.support\S) (fun i hi => (Finset.mem_sdiff.mp hi).1)
  rw [Finset.card_sdiff_of_subset hs] at H
  have E := Finset.sum_sdiff (f:=fun i => s2 (P.coeff i)) hs
  change _ ≤ ∑ i ∈ P.support, s2 (P.coeff i)
  omega

theorem sumset_card_lower (S : Finset ℕ) (hz : 0∈S) :
    2*S.card-1≤(S+S).card := by
  let m := S.max' ⟨0,hz⟩
  let T := (S.erase 0).image (fun i => m+i)
  have hm : m∈S := Finset.max'_mem _ _
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro a ha hat
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hat
    have nz := (Finset.mem_erase.mp hi).1
    have bound : a ≤ m := Finset.le_max' _ _ ha
    omega
  have sub : S∪T⊆S+S := by
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · exact Finset.mem_add.mpr ⟨0,hz,a,h,zero_add a⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_add.mpr ⟨m,hm,i,(Finset.mem_erase.mp hi).2,rfl⟩
  have H := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at H
  have ht : T.card=S.card-1 := by
    rw [show T=(S.erase 0).image (fun i => m+i) from rfl,
      Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h),Finset.card_erase_of_mem hz]
  omega

theorem witness_support_range {P : ℕ[X]} (hp : 0<P.natDegree) (h0 : Odd (P.coeff 0))
    (hs : coefficientWeight (P^2)≤10) : 2≤P.support.card ∧ P.support.card≤5 := by
  have zpos := Nat.odd_iff.mp h0
  have hz : 0∈P.support := Polynomial.mem_support_iff.mpr (by omega)
  have P0 : P≠0 := by rintro rfl; simp at hp
  have hd : P.natDegree∈P.support := Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr P0)
  have lb := sumset_card_lower P.support hz
  rw [←square_support P] at lb
  have ub : (P^2).support.card≤coefficientWeight (P^2) := subset_weight_bound _ _ (fun _ h => h)
  exact ⟨Finset.one_lt_card.mpr ⟨0,hz,P.natDegree,hd,(Nat.ne_of_gt hp).symm⟩,by omega⟩

end A261593Polynomial

#print axioms A261593Polynomial.square_support
#print axioms A261593Polynomial.coefficient_budget
#print axioms A261593Polynomial.witness_support_range
