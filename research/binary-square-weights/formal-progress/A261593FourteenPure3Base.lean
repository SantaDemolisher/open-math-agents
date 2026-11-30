import A261593FourteenSparse
import A261593FourteenAPBudget
import A261593PolynomialPatterns

namespace A261593ThreeFourteen
open OMA.S_oeis_a261593 A261593Weight A261593Fourteen

def pureState (b c : ℕ) (u : ℤ) : Prop :=
  s2 b+s2 c=13 ∧ s2 c=s2 (b*c)+s2 (c^2)+shiftWeight (b^2) c u

theorem pure_limits {b c : ℕ} {u : ℤ} (ob : Odd b) (oc : Odd c) (H : pureState b c u) :
    2 ≤ s2 b ∧ 7 ≤ s2 c ∧ s2 c ≤ 11 ∧ 4 ≤ s2 (c^2) ∧ 2 ≤ s2 (b*c) := by
  obtain ⟨input,budget⟩ := H
  have pb : 0 < b := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < c := by have := Nat.odd_iff.mp oc; omega
  have wa := weight_pos_of_pos pb
  have wc := weight_pos_of_pos pc
  have wm : 0 < shiftWeight (b^2) c u := by unfold shiftWeight; apply weight_pos_of_pos; positivity
  have sq := weight_pos_of_pos (by positivity : 0 < c^2)
  have hb : s2 b≠1 := by
    intro one
    obtain rfl := (odd_weight_one_iff ob).mp one
    rw [one_mul] at budget
    omega
  have ab := weight_product_ge_two (show 1 < s2 b by omega) pc
  have hc : 1 < s2 c := by omega
  have aa := weight_product_ge_two hc pc
  rw [←pow_two] at aa
  have sq2 : s2 (c^2)≠2 := by
    intro two
    obtain rfl := (odd_square_weight_two_iff oc).mp two
    have h : s2 3=2 := by decide
    omega
  have sq3 : s2 (c^2)≠3 := by
    intro three
    have low := A261593FourteenSparse.root_weight_three oc (by omega) three
    omega
  omega

theorem triangular_square_weight (b : ℕ) : 2*s2 (b^2) ≤ s2 b*(s2 b+1) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases z : b=0
    · subst b; decide
    let q := b/2
    have small : q < b := Nat.div_lt_self (by omega) (by decide)
    have I := ih q small
    rcases (show b=2*q ∨ b=2*q+1 by dsimp [q]; omega) with e|e
    · rw [e,mul_pow,weight_shift,double_weight]
      exact I
    · have de : (2*q+1)^2=1+2^2*(q^2+q) := by ring
      have one : s2 1=1 := by decide
      have bin := separated_weight (y:=q) (show 1 < 2^1 by decide)
      rw [pow_one,add_comm 1 (2*q),one] at bin
      rw [e,de,separated_weight (show 1 < 2^2 by decide),one,bin]
      have add := weight_add_le (q^2) q
      nlinarith only [add,I]

/-- Normalize the power-of-two endpoint without introducing any restriction
on the remaining relative shift. -/
theorem normalize_pure {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (wa : s2 a=1) (input : s2 a+s2 b+s2 c=14)
    (square : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=14) :
    ∃ B C : ℕ, Odd B ∧ Odd C ∧ ∃ u : ℤ, pureState B C u := by
  obtain ⟨i,ai⟩ := (weight_one_iff _).mp wa
  obtain ⟨j,B,ob,eb⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  obtain ⟨k,C,oc,ec⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
  subst b c
  have ar : a=2^i*1 := by simpa only [mul_one] using ai
  rw [ar,square_weight_shift,product_weight_shift,product_weight_shift,square_weight_shift] at square
  have mid : (2^j*B)^2+2*(2^i*1)*(2^k*C)=2^(2*j)*B^2+2^(i+k+1)*C := by
    rw [two_mul j,pow_add (2:ℕ) j j,pow_succ (2:ℕ) (i+k),pow_add (2:ℕ) i k]; ring
  rw [mid,relative_weight] at square
  simp only [one_mul,one_pow,show s2 1=1 by decide] at square
  rw [wa,weight_shift,weight_shift] at input
  exact ⟨B,C,ob,oc,((2*j:ℕ):ℤ)-(i+k+1:ℕ),by constructor <;> omega⟩

end A261593ThreeFourteen
#print axioms A261593ThreeFourteen.normalize_pure
