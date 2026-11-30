import A261593PowerSums
import A261593AlternatingQuotient

/-! Arithmetic certificates for the five-term progression branch. These are
auxiliary lemmas; the full carry/polynomial finiteness proof is separate. -/
namespace A261593Weight

open OMA.S_oeis_a261593

def FiveValuations (a b c d e : ℕ) : Prop :=
  2*b=a+c+1 ∧ a+d=b+c ∧ b+e=c+d ∧ 2*d=e+c+1

theorem three_valuation_equalities {a b c d e : ℕ}
    (h : (2*b=a+c+1 ∧ a+d=b+c ∧ b+e=c+d) ∨
      (2*b=a+c+1 ∧ a+d=b+c ∧ 2*d=e+c+1) ∨
      (2*b=a+c+1 ∧ b+e=c+d ∧ 2*d=e+c+1) ∨
      (a+d=b+c ∧ b+e=c+d ∧ 2*d=e+c+1)) : FiveValuations a b c d e := by
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h4⟩ | ⟨h1,h3,h4⟩ | ⟨h2,h3,h4⟩
  all_goals exact ⟨by omega,by omega,by omega,by omega⟩

theorem five_central_exponents {a b c d e : ℕ} (h : FiveValuations a b c d e) :
    a+e=2*c ∧ b+d=2*c+1 := by
  rcases h with ⟨h1,h2,h3,h4⟩
  constructor <;> omega

theorem five_central_coefficient {a b c d e : ℕ} (h : FiveValuations a b c d e) (u : ℕ) :
    (2^c*u)^2+2*2^a*2^e+2*2^b*2^d=2^(2*c)*(u^2+6) := by
  obtain ⟨hae,hbd⟩ := five_central_exponents h
  have hAE : 2^a*2^e=2^(2*c) := by rw [← pow_add,hae]
  have hBD : 2^b*2^d=2^(2*c+1) := by rw [← pow_add,hbd]
  have hC : (2^c)^2=2^(2*c) := by rw [← pow_mul,Nat.mul_comm c 2]
  calc
    _ = (2^c)^2*u^2+2*(2^a*2^e)+2*(2^b*2^d) := by ring
    _ = 2^(2*c)*u^2+2*2^(2*c)+2*2^(2*c+1) := by rw [hC,hAE,hBD]
    _ = _ := by rw [pow_succ]; ring

theorem five_central_weight {a b c d e : ℕ} (h : FiveValuations a b c d e) (u : ℕ) :
    s2 ((2^c*u)^2+2*2^a*2^e+2*2^b*2^d)=s2 (u^2+6) := by
  rw [five_central_coefficient h,weight_shift]

theorem mersenne_from_weight {u : ℕ} (h : s2 (u+1)=1) :
    ∃ t : ℕ, u=2^t-1 ∧ s2 u=t := by
  obtain ⟨t,ht⟩ := (weight_one_iff (u+1)).1 h
  have he : u=2^t-1 := by omega
  exact ⟨t,he,he ▸ mersenne_weight t⟩

theorem five_middle_odd_part {u : ℕ} (hs : s2 (u+1)=1) (hw : s2 u=5 ∨ s2 u=6) :
    u=31 ∨ u=63 := by
  obtain ⟨t,hu,ht⟩ := mersenne_from_weight hs
  rcases hw with hw | hw
  · left
    have he : t=5 := by omega
    norm_num [he] at hu
    exact hu
  · right
    have he : t=6 := by omega
    norm_num [he] at hu
    exact hu

theorem five_middle_weight_excess {a b c d e u : ℕ} (h : FiveValuations a b c d e)
    (hs : s2 (u+1)=1) (hw : s2 u=5 ∨ s2 u=6) :
    2 < s2 ((2^c*u)^2+2*2^a*2^e+2*2^b*2^d) := by
  rw [five_central_weight h]
  rcases five_middle_odd_part hs hw with rfl | rfl <;> decide

theorem binomial_plus_thirtyone (h : ℕ) : s2 ((1+2^h)+31)=1 ↔ h=5 := by
  have he : (1+2^h)+31=2^5*1+2^h*1 := by norm_num; omega
  rw [he,simple_sum_odd_parts (by decide : Odd 1) (by decide : Odd 1)]
  have hs : s2 (1+1)=1 := by decide
  simp only [hs,and_true]
  omega

theorem exceptional_five_middle : s2 (33^2+31)≠1 := by decide

end A261593Weight

#print axioms A261593Weight.three_valuation_equalities
#print axioms A261593Weight.five_middle_weight_excess
#print axioms A261593Weight.binomial_plus_thirtyone
#print axioms A261593Weight.exceptional_five_middle
