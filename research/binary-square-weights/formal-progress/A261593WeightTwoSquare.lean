import OMAStatements.S_oeis_a261593
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic

/-! Elementary binary-weight lemmas from the A261593 finiteness argument. -/

namespace A261593Weight

open OMA.S_oeis_a261593

private theorem weight_rec {n : ℕ} (hn : 0<n) : s2 n=n%2+s2 (n/2) := by
  unfold s2
  rw [Nat.digits_def' (by decide : 1<2) hn,List.sum_cons]

theorem weight_zero_iff (n : ℕ) : s2 n=0 ↔ n=0 := by
  constructor
  · intro h
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_contra hn
      have H := weight_rec (Nat.pos_of_ne_zero hn)
      have hdiv : n/2<n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hz := ih (n/2) hdiv (by omega)
      omega
  · rintro rfl
    decide

private theorem weight_pow_two (e : ℕ) : s2 (2^e)=1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    have hp : 0<(2:ℕ)^e := by positivity
    rw [pow_succ']
    unfold s2 at ih ⊢
    rw [Nat.digits_base_mul (by decide : 1<2) hp,List.sum_cons,zero_add,ih]

theorem weight_one_iff (n : ℕ) : s2 n=1 ↔ ∃ e : ℕ, n=2^e := by
  constructor
  · intro h
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hn : 0<n := by
        by_contra! H
        obtain rfl : n=0 := by omega
        contradiction
      have Hr := weight_rec hn
      by_cases he : n%2=0
      · obtain ⟨e,hh⟩ := ih (n/2) (Nat.div_lt_self hn (by decide)) (by omega)
        refine ⟨e+1,?_⟩
        rw [pow_succ]
        omega
      · have hh := (weight_zero_iff (n/2)).mp (by omega)
        exact ⟨0,by omega⟩
  · rintro ⟨e,rfl⟩
    exact weight_pow_two e

theorem weight_mul_one_iff (a b : ℕ) : s2 (a*b)=1 ↔ s2 a=1 ∧ s2 b=1 := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := (weight_one_iff (a*b)).mp h
    have hl : a∣2^e := he ▸ dvd_mul_right a b
    have hr : b∣2^e := he ▸ dvd_mul_left b a
    obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hl
    obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hr
    exact ⟨(weight_one_iff a).mpr ⟨u,hu⟩,(weight_one_iff b).mpr ⟨v,hv⟩⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨u,rfl⟩ := (weight_one_iff a).mp ha
    obtain ⟨v,rfl⟩ := (weight_one_iff b).mp hb
    exact (weight_one_iff _).mpr ⟨u+v,(pow_add _ _ _).symm⟩

private theorem four_dvd_pow_of_four_le {e : ℕ} (h : 4≤2^e) : 4∣2^e := by
  cases e with
  | zero => contradiction
  | succ e =>
    cases e with
    | zero => contradiction
    | succ e =>
      refine ⟨2^e,?_⟩
      rw [pow_succ,pow_succ]
      ring

theorem odd_square_weight_two_iff {n : ℕ} (ho : Odd n) : s2 (n^2)=2 ↔ n=3 := by
  constructor
  · intro h
    have hodd : Odd (n^2) := ho.pow
    have hmod := Nat.odd_iff.mp hodd
    have hp : 0<n^2 := by omega
    have H := weight_rec hp
    obtain ⟨e,he⟩ := (weight_one_iff (n^2/2)).mp (by omega)
    have heq : n^2=2^(e+1)+1 := by rw [pow_succ (2:ℕ) e]; omega
    obtain ⟨m,rfl⟩ := ho
    have hprod : (2*m)*(2*m+2)=2^(e+1) := by nlinarith only [heq]
    have hl : 2*m∣2^(e+1) := hprod ▸ dvd_mul_right (2*m) (2*m+2)
    have hr : 2*m+2∣2^(e+1) := hprod ▸ dvd_mul_left (2*m+2) (2*m)
    obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hl
    obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hr
    have hm : m≠0 := by
      rintro rfl
      have HH : (2:ℕ)^(e+1)>0 := by positivity
      omega
    by_contra hne
    have h4u := four_dvd_pow_of_four_le (show 4≤2^u by omega)
    have h4v := four_dvd_pow_of_four_le (show 4≤2^v by omega)
    rw [←hu] at h4u
    rw [←hv] at h4v
    omega
  · rintro rfl
    decide

end A261593Weight

#print axioms A261593Weight.weight_one_iff
#print axioms A261593Weight.weight_mul_one_iff
#print axioms A261593Weight.odd_square_weight_two_iff
