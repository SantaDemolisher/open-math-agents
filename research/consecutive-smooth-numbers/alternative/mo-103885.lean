import OMAStatements.S_mo_103885
import Mathlib
namespace SmoothProgressions

def SmoothUpTo (B n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣n → p≤B
lemma lts_prime_count (B : ℕ) :
    (B+1).primesBelow.card ≤ B/2 + 1 := by
  classical
  let label := fun p : ℕ => if p = 2 then 0 else p / 2
  have h : (B+1).primesBelow.card ≤ (Finset.range (B/2+1)).card := by
    apply Finset.card_le_card_of_injOn label
    · intro p hp
      have hb := (Nat.mem_primesBelow.mp hp).1
      apply Finset.mem_range.mpr
      dsimp [label]
      split <;> omega
    · intro p hp q hq hpq
      have pp := (Nat.mem_primesBelow.mp hp).2
      have pq := (Nat.mem_primesBelow.mp hq).2
      have p2 := pp.two_le
      have q2 := pq.two_le
      have po := pp.eq_two_or_odd
      have qo := pq.eq_two_or_odd
      dsimp [label] at hpq
      split at hpq <;> split at hpq <;> omega
  simpa using h

lemma lts_coverage (A B : ℕ)
    (cover : ∀ y : ℕ, 0 < y → y < A → ∃ s : ℕ, s < B ∧
      SmoothUpTo B (y + A*s + 1)) :
    A - 1 ≤ 2 ^ (B / 2 + 1) * Nat.sqrt (A * B) := by
  classical
  let D := Finset.Ico 1 A
  let G := Nat.smoothNumbersUpTo (A*B) (B+1)
  have witnesses (y : D) : ∃ s : ℕ, s < B ∧
      SmoothUpTo B (y.val + A*s + 1) :=
    cover y.val (Finset.mem_Ico.mp y.property).1 (Finset.mem_Ico.mp y.property).2
  choose s hs hsm using witnesses
  have into (y : D) : y.val + A*s y + 1 ∈ G := by
    apply Nat.mem_smoothNumbersUpTo.mpr
    constructor
    · have h₁ := (Finset.mem_Ico.mp y.property).2
      have h₂ := Nat.mul_le_mul_left A (show s y + 1 ≤ B from hs y)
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
    have hy := (Finset.mem_Ico.mp y.property).2
    have hz := (Finset.mem_Ico.mp z.property).2
    apply Subtype.ext
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz] using modEq
  have le := Finset.card_le_card_of_injective inj
  have le' : A - 1 ≤ G.card := by simpa only [D, Nat.card_Ico] using le
  exact le'.trans ((Nat.smoothNumbersUpTo_card_le (A*B) (B+1)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (lts_prime_count B))))


/-- Uniformly in all A above c·exp(2^k), even the first factor of
each proposed consecutive block fails the smoothness condition for one residue. -/
theorem uniform_first_factor (c : ℝ) (hc : 0<c) : ∃ K : ℕ, 0<K ∧
    ∀ k : ℕ, K≤k → ∀ A : ℕ, c*Real.exp ((2:ℝ)^k)≤(A:ℝ) →
      ∃ y : ℕ, 0<y ∧ y<A ∧ ∀ s : ℕ, s<2^k → ¬SmoothUpTo (2^k) (y+A*s+1) := by
  obtain ⟨L,hL⟩ := exists_nat_gt c⁻¹
  have hL' : 1 ≤ c*(2:ℝ)^L := by
    have more : (L:ℝ)<(2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n:=L))
    have h := mul_le_mul_of_nonneg_left (hL.trans more).le hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at h
  refine ⟨L+10,by omega,?_⟩
  intro k hk A low
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  let k := L+10+j
  let d := 2^(L+8+j)
  have hd : L+k+4 ≤ d := by
    have general (u : ℕ) : 2*u+14 ≤ 2^(u+8) := by
      induction u with
      | zero => decide
      | succ u ih =>
        rw [show u.succ+8=(u+8)+1 by omega, pow_succ]
        omega
    have h := general (L+j)
    dsimp [k,d]
    rw [show L+8+j=(L+j)+8 by omega]
    omega
  have hb : (2:ℕ)^k = 4*d := by
    dsimp [k,d]
    rw [show L+10+j=(L+8+j)+2 by omega,pow_add]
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

  let B := (2:ℕ)^k
  let C := 2^(B/2+1)
  have escale : B+k+4+L ≤ 5*d := by dsimp [B];omega
  have minA : (2:ℕ)^(B+k+4) ≤ A := by
    have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) escale
    have hr : (2:ℝ)^(B+k+4+L) ≤ (2:ℝ)^(5*d) := by exact_mod_cast h
    have lower : c*Real.exp ((2:ℝ)^k)≤(A:ℝ) := low
    have realBound := (mul_le_mul_of_nonneg_left (hr.trans growth) hc.le).trans lower
    rw [pow_add (2:ℝ) (B+k+4) L] at realBound
    have rb : (2:ℝ)^(B+k+4)≤(A:ℝ) := by
      calc
        _ = (2:ℝ)^(B+k+4)*1 := by ring
        _ ≤ (2:ℝ)^(B+k+4)*(c*(2:ℝ)^L) := by gcongr
        _ = c*((2:ℝ)^(B+k+4)*(2:ℝ)^L) := by ring
        _ ≤ (A:ℝ) := realBound
    exact_mod_cast rb
  have cap : (2*C)^2*B ≤ A := by
    have id : (2*C)^2*B=2^((B/2+2)*2+k) := by
      dsimp only [C,B]
      rw [show 2*2^(2^k/2+1)=2^((2^k/2+1)+1) by rw [pow_succ];omega,←pow_mul,←pow_add]
    rw [id]
    exact (Nat.pow_le_pow_right (by decide) (by omega : (B/2+2)*2+k≤B+k+4)).trans minA
  have hs : (2*C*Nat.sqrt (A*B))^2 ≤ A^2 := calc
    _ = (2*C)^2*(Nat.sqrt (A*B))^2 := mul_pow ..
    _ ≤ (2*C)^2*(A*B) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ = ((2*C)^2*B)*A := by ring
    _ ≤ A*A := Nat.mul_le_mul_right A cap
    _ = A^2 := by ring
  have hprod : 2*(C*Nat.sqrt (A*B)) ≤ A := by
    rw [←Nat.mul_assoc]
    exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp hs
  have ha : 4≤A := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤B+k+4)).trans minA
  classical
  by_contra! h
  have cover := lts_coverage A B (by simpa only [B,k] using h)
  change A-1 ≤ C*Nat.sqrt (A*B) at cover
  omega

end SmoothProgressions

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

theorem OMA.solution : type_of% @OMA.S_mo_103885.main := SmoothProgressions.alternative_statement
