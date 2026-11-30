import A261593SeparatedBlocks
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Binary coefficient-weight separation for arbitrary natural polynomials. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial

def coefficientWeight (P : ℕ[X]) : ℕ := P.sum fun _ a => s2 a

private theorem packed_blocks (f : ℕ→ℕ) (t n : ℕ) (hf : ∀ i<n, f i<2^t) :
    (∑ i ∈ Finset.range n, f i*2^(t*i))<2^(t*n) ∧
    s2 (∑ i ∈ Finset.range n, f i*2^(t*i))=∑ i ∈ Finset.range n, s2 (f i) := by
  induction n with
  | zero => simp [show s2 0=0 by decide]
  | succ n ih =>
    obtain ⟨hbound,hweight⟩ := ih (fun i hi => hf i (by omega))
    have fn : f n<2^t := hf n (by omega)
    let S := ∑ i ∈ Finset.range n, f i*2^(t*i)
    let M := (2:ℕ)^(t*n)
    have small : S<M := hbound
    have term : S+f n*M<(f n+1)*M := by rw [add_mul,one_mul]; omega
    have big := Nat.mul_le_mul_right M (show f n+1≤2^t by omega)
    rw [Finset.sum_range_succ,Finset.sum_range_succ (f:=fun i => s2 (f i))]
    constructor
    · change S+f n*M<2^(t*(n+1))
      rw [show t*(n+1)=t+t*n by ring,pow_add]
      exact term.trans_le big
    · rw [mul_comm (f n) _,separated_weight hbound,hweight]

theorem weight_eval (P : ℕ[X]) (t : ℕ) (ht : P.eval 1≤t) :
    s2 (P.eval (2^t))=coefficientWeight P := by
  have H : P.eval 1=∑ i ∈ Finset.range (P.natDegree+1),P.coeff i := by
    simp [Polynomial.eval_eq_sum_range]
  have hh : ∀ i<P.natDegree+1,P.coeff i<2^t := by
    intro i hi
    have L := Finset.single_le_sum (f:=P.coeff) (fun j _ => Nat.zero_le (P.coeff j))
      (Finset.mem_range.mpr hi)
    have pt := Nat.lt_two_pow_self (n:=t)
    omega
  have Q := (packed_blocks P.coeff t (P.natDegree+1) hh).2
  rw [Polynomial.eval_eq_sum_range,coefficientWeight,P.sum_over_range (fun _ => (by decide : s2 0=0))]
  simpa only [pow_mul] using Q

theorem weight_pair_of_ray (P : ℕ[X]) (k : ℕ)
    (H : ∀ t : ℕ, s2 (P.eval (2^t))=k ∧ s2 ((P.eval (2^t))^2)=k) :
    coefficientWeight P=k ∧ coefficientWeight (P^2)=k := by
  let t := P.eval 1+(P^2).eval 1
  obtain ⟨ha,hb⟩ := H t
  have hu := weight_eval P t (by dsimp [t]; omega)
  have hv := weight_eval (P^2) t (by dsimp [t]; omega)
  rw [Polynomial.eval_pow] at hv
  exact ⟨hu.symm.trans ha,hv.symm.trans hb⟩

end A261593Polynomial

#print axioms A261593Polynomial.weight_eval
#print axioms A261593Polynomial.weight_pair_of_ray
