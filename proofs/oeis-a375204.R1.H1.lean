import OMAReductions.R_oeis_a375204_R1
import Mathlib

/-! The record index for the value 2^k is m = 3 * 4^k.

* Every representation of 3 * 4^k as a sum of three integer squares has all three squares equal
  to 4^k (descent modulo 4), so the least possible first coordinate is 2^k.
* If j < 3 * 4^k is a sum of three squares, one of the squares is below 4^k, and that coordinate
  can be put first, so the least first coordinate is below 2^k. If j is not a sum of three
  squares the value is -1. -/

namespace A375204

lemma sq_mod_four (t : ℤ) : (t ^ 2 % 4 = 0 ∧ t % 2 = 0) ∨ t ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd' t with ⟨a, rfl | rfl⟩
  · left
    refine ⟨?_, by omega⟩
    have : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
    rw [this]
    omega
  · right
    have : (2 * a + 1) ^ 2 = 4 * (a ^ 2 + a) + 1 := by ring
    rw [this]
    omega

lemma all_eq (k : ℕ) : ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 3 * 4 ^ k →
    x ^ 2 = 4 ^ k ∧ y ^ 2 = 4 ^ k ∧ z ^ 2 = 4 ^ k := by
  induction k with
  | zero =>
    intro x y z h
    simp only [pow_zero, mul_one] at h ⊢
    have hx0 := sq_nonneg x
    have hy0 := sq_nonneg y
    have hz0 := sq_nonneg z
    have small : ∀ t : ℤ, t ^ 2 ≤ 3 → t ^ 2 = 0 ∨ t ^ 2 = 1 := by
      intro t ht
      have h1 : -2 < t := by nlinarith
      have h2 : t < 2 := by nlinarith
      interval_cases t <;> simp
    rcases small x (by linarith) with hx | hx <;> rcases small y (by linarith) with hy | hy <;>
      rcases small z (by linarith) with hz | hz <;> omega
  | succ k ih =>
    intro x y z h
    have h4 : (4 : ℤ) ^ (k + 1) = 4 * 4 ^ k := by ring
    rw [h4] at h ⊢
    have hx := sq_mod_four x
    have hy := sq_mod_four y
    have hz := sq_mod_four z
    have hx2 : x % 2 = 0 := by omega
    have hy2 : y % 2 = 0 := by omega
    have hz2 : z % 2 = 0 := by omega
    obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a := ⟨x / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b := ⟨y / 2, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = 2 * c := ⟨z / 2, by omega⟩
    have h' : a ^ 2 + b ^ 2 + c ^ 2 = 3 * 4 ^ k := by nlinarith
    obtain ⟨ha, hb, hc⟩ := ih a b c h'
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma four_pow (k : ℕ) : (4 : ℤ) ^ k = (2 ^ k) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma natAbs_lt (k : ℕ) (t : ℤ) (h : t ^ 2 < 4 ^ k) : t.natAbs < 2 ^ k := by
  by_contra hc
  have h1 : 2 ^ k ≤ t.natAbs := Nat.le_of_not_lt hc
  have h2 : ((2 : ℤ) ^ k) ≤ (t.natAbs : ℤ) := by exact_mod_cast h1
  have h3 : ((2 : ℤ) ^ k) ^ 2 ≤ (t.natAbs : ℤ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  rw [Int.natAbs_sq, ← four_pow] at h3
  linarith

lemma small_witness (k j : ℕ) (hj : j < 3 * 4 ^ k) (x : ℕ) (y z : ℤ)
    (h : (j : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2) :
    ∃ x' : ℕ, x' < 2 ^ k ∧ ∃ y' z' : ℤ, (j : ℤ) = (x' : ℤ) ^ 2 + y' ^ 2 + z' ^ 2 := by
  have hj' : (j : ℤ) < 3 * 4 ^ k := by exact_mod_cast hj
  by_cases hx : (x : ℤ) ^ 2 < 4 ^ k
  · refine ⟨x, ?_, y, z, h⟩
    have := natAbs_lt k (x : ℤ) hx
    simpa using this
  by_cases hy : y ^ 2 < 4 ^ k
  · refine ⟨y.natAbs, natAbs_lt k y hy, (x : ℤ), z, ?_⟩
    rw [Int.natAbs_sq]
    linarith
  have hz : z ^ 2 < 4 ^ k := by linarith
  refine ⟨z.natAbs, natAbs_lt k z hz, (x : ℤ), y, ?_⟩
  rw [Int.natAbs_sq]
  linarith

end A375204

open Classical in
theorem OMA.solution : OMA.R_oeis_a375204_R1.H1 := by
  intro k
  refine ⟨3 * 4 ^ k, ?_, ?_⟩
  · unfold OMA.S_oeis_a375204.a
    have hex : ∃ x : ℕ, ∃ y z : ℤ,
        ((3 * 4 ^ k : ℕ) : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 := by
      refine ⟨2 ^ k, 2 ^ k, 2 ^ k, ?_⟩
      push_cast
      rw [A375204.four_pow]
      ring
    rw [dif_pos hex]
    have hfind : Nat.find hex = 2 ^ k := by
      rw [Nat.find_eq_iff]
      refine ⟨?_, ?_⟩
      · refine ⟨2 ^ k, 2 ^ k, ?_⟩
        push_cast
        rw [A375204.four_pow]
        ring
      · rintro n hn ⟨y, z, h⟩
        push_cast at h
        have h1 := (A375204.all_eq k (n : ℤ) y z h.symm).1
        have h2 : (n : ℤ) < 2 ^ k := by exact_mod_cast hn
        have h3 : (n : ℤ) ^ 2 < (2 ^ k) ^ 2 :=
          pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
        rw [← A375204.four_pow] at h3
        linarith
    rw [hfind]
    push_cast
    rfl
  · intro j hj
    unfold OMA.S_oeis_a375204.a
    split_ifs with h
    · obtain ⟨x, y, z, hxyz⟩ := id h
      obtain ⟨x', hx', hw⟩ := A375204.small_witness k j hj x y z hxyz
      have hle : Nat.find h ≤ x' := Nat.find_min' h hw
      have : Nat.find h < 2 ^ k := lt_of_le_of_lt hle hx'
      exact_mod_cast this
    · have : (0 : ℤ) < 2 ^ k := by positivity
      linarith
