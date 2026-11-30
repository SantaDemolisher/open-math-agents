import A261593OuterWeights
import Mathlib.Data.Nat.Factorization.Basic

/-! Recognition of a power of two among sums of two positive binary blocks. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem odd_weight_one_iff {x : ℕ} (hx : Odd x) : s2 x=1 ↔ x=1 := by
  constructor
  · intro h
    obtain ⟨e,rfl⟩ := (weight_one_iff x).mp h
    cases e with
    | zero => rfl
    | succ e =>
      rw [pow_succ] at hx
      have H := Nat.odd_iff.mp hx
      omega
  · rintro rfl
    decide

private theorem unequal_shifts {u v a b : ℕ} (huv : u<v) (ha : Odd a) (hb : Odd b) :
    s2 (2^u*a+2^v*b)≠1 := by
  obtain ⟨t,ht⟩ : ∃ t, v=u+(t+1) := ⟨v-u-1,by omega⟩
  rw [ht,pow_add,show 2^u*a+(2^u*2^(t+1))*b=2^u*(a+2^(t+1)*b) by ring,weight_shift]
  have ho : Odd (a+2^(t+1)*b) := by
    obtain ⟨j,hj⟩ := ha
    refine ⟨j+2^t*b,?_⟩
    rw [hj,pow_succ]
    ring
  have hap := Nat.odd_iff.mp ha
  have hbp := Nat.odd_iff.mp hb
  have powpos : 0<(2:ℕ)^(t+1) := by positivity
  have pos := Nat.mul_pos powpos (show 0<b by omega)
  intro h
  have H := (odd_weight_one_iff ho).mp h
  omega

theorem simple_sum_odd_parts {u v a b : ℕ} (ha : Odd a) (hb : Odd b) :
    s2 (2^u*a+2^v*b)=1 ↔ u=v ∧ s2 (a+b)=1 := by
  by_cases h : u=v
  · subst v
    rw [←mul_add,weight_shift]
    simp
  · have hn : s2 (2^u*a+2^v*b)≠1 := by
      rcases lt_or_gt_of_ne h with hl|hg
      · exact unequal_shifts hl ha hb
      · rw [add_comm]
        exact unequal_shifts hg hb ha
    simp [h,hn]

theorem square_and_cross_simple {a b c u v w : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    s2 ((2^v*b)^2+2*(2^u*a)*(2^w*c))=1 ↔
      2*v=u+w+1 ∧ s2 (b^2+a*c)=1 := by
  have E : (2^v*b)^2+2*(2^u*a)*(2^w*c)=2^(2*v)*b^2+2^(u+w+1)*(a*c) := by
    rw [two_mul v,pow_add (2:ℕ) v v,pow_succ (2:ℕ) (u+w),pow_add (2:ℕ) u w]
    ring
  rw [E]
  exact simple_sum_odd_parts hb.pow (ha.mul hc)

private theorem odd_square_residue {b : ℕ} (hb : Odd b) : ∃ j : ℕ, b^2=8*j+1 := by
  obtain ⟨i,hi⟩ := hb
  by_cases h : i%2=0
  · have E : i=2*(i/2) := by omega
    refine ⟨(i/2)*(2*(i/2)+1),?_⟩
    nlinarith only [congrArg (fun x : ℕ => x^2) hi,congrArg (fun x : ℕ => (2*x+1)^2) E]
  · have E : i=2*(i/2)+1 := by omega
    refine ⟨(i/2+1)*(2*(i/2)+1),?_⟩
    nlinarith only [congrArg (fun x : ℕ => x^2) hi,congrArg (fun x : ℕ => (2*x+1)^2) E]

private theorem pow_eight_or_small (e : ℕ) : 8∣2^e ∨ 2^e=1 ∨ 2^e=2 ∨ 2^e=4 := by
  by_cases h : 3≤e
  · left
    obtain ⟨t,ht⟩ : ∃ t,e=3+t := ⟨e-3,by omega⟩
    exact ⟨2^t,by rw [ht,pow_add]; norm_num⟩
  · interval_cases e <;> decide

theorem odd_square_plus_three {b : ℕ} (hb : Odd b) : s2 (b^2+3)=1 ↔ b=1 := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := odd_square_residue hb
    obtain ⟨e,he⟩ := (weight_one_iff _).mp h
    have E := pow_eight_or_small e
    have HH : b^2=1 := by omega
    nlinarith
  · rintro rfl
    decide

theorem odd_square_plus_nine {b : ℕ} (hb : Odd b) : s2 (b^2+9)≠1 := by
  intro h
  obtain ⟨j,hj⟩ := odd_square_residue hb
  obtain ⟨e,he⟩ := (weight_one_iff _).mp h
  have E := pow_eight_or_small e
  omega

end A261593Weight

#print axioms A261593Weight.simple_sum_odd_parts
#print axioms A261593Weight.square_and_cross_simple
#print axioms A261593Weight.odd_square_plus_three
#print axioms A261593Weight.odd_square_plus_nine
