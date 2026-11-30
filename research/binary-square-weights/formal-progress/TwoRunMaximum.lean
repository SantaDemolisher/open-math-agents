import TwoRunsAll
namespace TwoRuns
open A261593Weight FourteenRuns OMA.S_oeis_a261593

theorem input_weight (a b g : ℕ) : s2 (number a b g)=a+b := by
  change s2 (ones a+2^(a+g)*ones b)=_
  have pos := Nat.two_pow_pos a
  have mono := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a≤a+g by omega)
  have lt : ones a<2^(a+g) := by unfold ones; omega
  rw [separated_weight lt,weight_ones,weight_ones]

theorem equal_weights {a b g : ℕ} (ha : 0<a) (hb : 0<b) (hg : 0<g) :
    s2 (number a b g ^2)=s2 (number a b g) ↔
    (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨
    (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b) := by
  rw [input_weight]
  exact equal_iff ha hb hg

theorem below (a b g : ℕ) : number a b g < 2^(a+b+g) := by
  have mon := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show a≤a+g by omega)
  have pos := Nat.two_pow_pos a
  have high : 2^(a+g)*(2^b-1)+2^(a+g) = 2^(a+g)*2^b := by
    rw [←Nat.mul_succ]
    have h := Nat.two_pow_pos b
    congr 1
    omega
  have ex : a+b+g=a+g+b := by omega
  rw [ex,pow_add]
  unfold number
  omega

theorem largest_two_run {k : ℕ} (hk : 5≤k) :
    let N := number (k-1) 1 (k-3)
    s2 N=k ∧ s2 (N^2)=k ∧ ∀ a b g : ℕ, 0<a → 0<b → 0<g →
      a+b=k → s2 (number a b g ^2)=k → number a b g ≤ N := by
  dsimp only
  have chosen : s2 (number (k-1) 1 (k-3)^2)=(k-1)+1 :=
    (equal_iff (by omega) (by decide) (by omega)).mpr (Or.inl ⟨by omega,by omega⟩)
  refine ⟨by rw [input_weight];omega,by omega,?_⟩
  intro a b g ha hb hg w sq
  have regions := (equal_iff ha hb hg).mp (sq.trans w.symm)
  by_cases edge : b=1 ∧ g=k-3
  · obtain ⟨rfl,rfl⟩ := edge
    have ea : a = k - 1 := by omega
    rw [ea]
  have gap : a+b+g ≤ (k-1)+(k-3) := by rcases regions with h|h|h <;> omega
  have bound := (below a b g).le.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) gap)
  exact bound.trans (by simp [number])

end TwoRuns
#print axioms TwoRuns.equal_weights
#print axioms TwoRuns.largest_two_run
