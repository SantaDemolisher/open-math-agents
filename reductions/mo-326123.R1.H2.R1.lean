import OMAReductions.R_mo_326123_R1
import Mathlib

namespace OMA.R_mo_326123_R1_H2_R1

private lemma power_shape (p : ℕ) (hp : 0 < p) (e : ℕ) :
    ∃ k : ℕ, p^e = 1+(p-1)*k := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  induction e with
  | zero => exact ⟨0,by simp⟩
  | succ e ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨1+(q+1)*k, ?_⟩
    simp only [Nat.succ_sub_one] at h ⊢
    rw [pow_succ,h,Nat.succ_eq_add_one]
    ring

private lemma strip (n p : ℕ) (hp : p.Prime) (hw : p^2 ∣ 2^(p-1)-1)
    (hs : p^2 ∣ 2^n+2) : p^2 ∣ 2^(ordCompl[p] n)+2 := by
  have hw' : (2 : ZMod (p^2))^(p-1) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hw
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at h
    exact h
  let m := ordCompl[p] n
  obtain ⟨k,hk⟩ := power_shape p hp.pos (n.factorization p)
  have hdec := Nat.ordProj_mul_ordCompl_eq_self n p
  change p^(n.factorization p)*m = n at hdec
  have hx : (2:ZMod (p^2))^n = 2^m := by
    rw [← hdec,hk]
    rw [show (1 + (p-1)*k)*m = m+(p-1)*(k*m) by ring, pow_add, pow_mul, hw']
    simp
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hs
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast at h ⊢
  change (2:ZMod (p^2))^m+2=0
  rwa [← hx]

/-- In the finite cofactor range, the numbers to factor are independent of p's exponent in n. -/
def H1 : Prop := ∀ m p : ℕ, 0 < m → m ≤ 64 → p.Prime →
    p^2 ∣ 2^(p-1)-1 → ¬ p^2 ∣ 2^m+2

/-- Only test p-free cofactors above 64 whose smaller exponential already has the square divisor. -/
def H2 : Prop := ∀ n p : ℕ, 0 < n → n ∣ 2^n+2 → p.Prime →
    p ≠ 1093 → p ≠ 3511 → p^2 ∣ 2^(p-1)-1 →
    64 < ordCompl[p] n → p^2 ∣ 2^(ordCompl[p] n)+2 → ¬ p^2 ∣ n

theorem main : H1 → H2 → OMA.R_mo_326123_R1.H2 := by
  intro small large n p hn hd hp h1 h2 hw hs
  have hc := strip n p hp hw (hs.trans hd)
  by_cases h : ordCompl[p] n ≤ 64
  · exact small _ _ (Nat.ordCompl_pos p hn.ne') h hp hw hc
  · exact large n p hn hd hp h1 h2 hw (by omega) hc hs

end OMA.R_mo_326123_R1_H2_R1
