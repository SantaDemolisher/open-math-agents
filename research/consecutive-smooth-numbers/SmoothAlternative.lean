import UniformSmoothGap
namespace SmoothProgressions
lemma lts_scale (k₀ : ℕ) : ∃ k m : ℕ, k₀ ≤ k ∧ 0 < k ∧
    Real.exp ((2:ℝ)^k) ≤ ((2:ℕ)^m : ℝ) ∧ ((2:ℕ)^m : ℝ) ≤ 2 * Real.exp ((2:ℝ)^k) ∧
    2 ^ ((2^k)/2+1) * Nat.sqrt ((2^m)*(2^k)) < (2^m)-1 := by
  let k := k₀ + 10
  let d := 2 ^ (k₀ + 8)
  have hd : k + 4 ≤ d := by
    dsimp [d,k]
    induction k₀ with
    | zero => decide
    | succ j ih =>
      rw [show j.succ + 8 = (j+8)+1 by omega, pow_succ]
      omega
  have hb : (2:ℕ)^k = 4*d := by
    dsimp [k,d]
    rw [show k₀ + 10 = (k₀+8)+2 by omega, pow_add]
    ring
  have hbr : (2:ℝ)^k = (d:ℝ)*4 := by exact_mod_cast (hb.trans (Nat.mul_comm 4 d))
  have h4 : (32:ℝ) ≤ Real.exp 4 := by
    have a : (5/2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) a 4
    rw [show (4:ℝ) = (4:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
    norm_num at b ⊢
    linarith
  have growth : (2:ℝ)^(5*d) ≤ Real.exp ((2:ℝ)^k) := by
    rw [hbr, Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num; exact h4) d
  obtain ⟨j, hj, htop⟩ := exists_nat_pow_near (x := Real.exp ((2:ℝ)^k))
    (by rw [Real.one_le_exp_iff]; positivity) (by norm_num : (1:ℝ) < 2)
  let m := j+1
  have hbound : (2:ℝ)^m ≤ 2 * Real.exp ((2:ℝ)^k) := by
    dsimp [m]
    rw [pow_succ, mul_comm]
    gcongr
  have hm : 5*d ≤ m := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (growth.trans htop.le)
  refine ⟨k,m,by dsimp [k]; omega,by dsimp [k]; omega,?_,?_,?_⟩
  · exact_mod_cast htop.le
  · exact_mod_cast hbound
  · let C : ℕ := 2 ^ ((2^k)/2+1)
    let A : ℕ := 2^m
    let B : ℕ := 2^k
    have cap : (2*C)^2*B ≤ A := by
      dsimp [C,B,A]
      rw [show 2 * 2 ^ (2 ^ k / 2 + 1) = 2 ^ ((2 ^ k / 2 + 1) + 1) by rw [pow_succ]; omega,
        ← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega
    have hs : (2*C*Nat.sqrt (A*B))^2 ≤ A^2 := calc
      _ = (2*C)^2*(Nat.sqrt (A*B))^2 := mul_pow .. 
      _ ≤ (2*C)^2*(A*B) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ = ((2*C)^2*B)*A := by ring
      _ ≤ A*A := Nat.mul_le_mul_right A cap
      _ = A^2 := by ring
    have hprod : 2*(C*Nat.sqrt (A*B)) ≤ A := by
      rw [← Nat.mul_assoc]
      exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp hs
    have ha : 4 ≤ A := by
      change 2^2 ≤ (2:ℕ)^m
      apply Nat.pow_le_pow_right (by decide)
      omega
    change C * Nat.sqrt (A*B) < A - 1
    omega



theorem alternative_statement :
    ¬ ∀ c C : ℝ, 0 < c → c ≤ C → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
      ∀ A : ℕ, 0 < A → c * Real.exp (2 ^ k) ≤ (A : ℝ) →
        (A : ℝ) ≤ C * Real.exp (2 ^ k) → A ∈ Nat.smoothNumbers (2 ^ k + 1) →
      ∀ y₀ : ℕ, 0 < y₀ → y₀ < A → ∃ s : ℕ, s < 2 ^ k ∧
        (∏ j ∈ Finset.range k, (y₀ + A * s + (j+1))) ∈ Nat.smoothNumbers (2 ^ k + 1) := by
  intro h
  obtain ⟨K,hK⟩ := h 1 2 (by norm_num) (by norm_num)
  obtain ⟨k,m,hk,hkp,lo,hi,strict⟩ := lts_scale K
  have smooth : 2^m ∈ Nat.smoothNumbers (2^k+1) := by
    apply Nat.mem_smoothNumbers'.mpr
    intro p hp hd
    have e : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    rw [e]
    have pos := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤k by omega)
    omega
  have cover := hK k hk hkp (2^m) (by positivity) (by simpa using lo) (by simpa using hi) smooth
  apply (Nat.not_le_of_lt strict) (lts_coverage _ _ ?_)
  intro y hy ha
  obtain ⟨s,hs,good⟩ := cover y hy ha
  refine ⟨s,hs,?_⟩
  intro p hp hd
  have e : y+2^m*s+1 ∣ ∏ j ∈ Finset.range k, (y+2^m*s+(j+1)) :=
    Finset.dvd_prod_of_mem (fun j : ℕ => y+2^m*s+(j+1)) (Finset.mem_range.mpr hkp : 0∈Finset.range k)
  exact Nat.le_of_lt_succ ((Nat.mem_smoothNumbers'.mp good) p hp (hd.trans e))
end SmoothProgressions
#print axioms SmoothProgressions.alternative_statement
