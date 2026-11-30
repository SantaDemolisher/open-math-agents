import UniformSmoothGap
namespace SmoothProgressions
/-- A counting bound valid for any shift window and any collection of
residues admitting at least one smooth first factor. -/
theorem represented_residues (A B S : ℕ) (D : Finset ℕ) (sub : D ⊆ Finset.Ico 1 A)
    (cover : ∀ y ∈ D, ∃ s : ℕ, s<S ∧ SmoothUpTo B (y+A*s+1)) :
    D.card ≤ 2^(B/2+1)*Nat.sqrt (A*S) := by
  classical
  let G := Nat.smoothNumbersUpTo (A*S) (B+1)
  have witnesses (y : D) : ∃ s : ℕ, s < S ∧
      SmoothUpTo B (y.val + A*s + 1) :=
    cover y.val y.property
  choose s hs hsm using witnesses
  have into (y : D) : y.val + A*s y + 1 ∈ G := by
    apply Nat.mem_smoothNumbersUpTo.mpr
    constructor
    · have h₁ := (Finset.mem_Ico.mp (sub y.property)).2
      have h₂ := Nat.mul_le_mul_left A (show s y + 1 ≤ S from hs y)
      rw [Nat.mul_succ] at h₂
      omega
    · apply Nat.mem_smoothNumbers'.mpr
      intro p hp hd
      exact Nat.lt_succ_of_le (hsm y p hp hd)
  let f : D → G := fun y => ⟨_, into y⟩
  have inj : Function.Injective f := by
    intro y z eq
    have e : y.val + A*s y + 1 = z.val + A*s z + 1 := congrArg Subtype.val eq
    have modEq := congrArg (fun n : ℕ => n % A) (Nat.add_right_cancel e)
    have hy := (Finset.mem_Ico.mp (sub y.property)).2
    have hz := (Finset.mem_Ico.mp (sub z.property)).2
    apply Subtype.ext
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz] using modEq
  have le := Finset.card_le_card_of_injective inj
  exact le.trans ((Nat.smoothNumbersUpTo_card_le (A*S) (B+1)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (lts_prime_count B))))


end SmoothProgressions
#print axioms SmoothProgressions.represented_residues
