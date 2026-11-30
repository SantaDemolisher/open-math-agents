import A261593AlternatingQuotient
import A261593OuterWeights

namespace FourteenRuns
open OMA.S_oeis_a261593 A261593Weight

def ones (u : ℕ) := 2^u-1

theorem weight_ones (u : ℕ) : s2 (ones u)=u := A261593Weight.mersenne_weight u

private theorem prod_split (a d : ℕ) :
    ones (a+1)*ones (a+1+d) =
      (1+2^(a+1)*ones d)+2^(a+1+d)*(2*ones a) := by
  unfold ones
  rw [pow_add (2:ℕ) (a+1) d, pow_succ (2:ℕ) a]
  obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos a))
  obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos d))
  rw [hx,hy]
  have h1 : x.succ*2-1=2*x+1 := by omega
  have h2 : x.succ*2*y.succ-1=x.succ*2*y+(2*x+1) := by
    rw [Nat.mul_succ]
    omega
  simp only [h1,h2,Nat.succ_sub_one,Nat.succ_eq_add_one]
  ring

private theorem prod_ordered (a d : ℕ) :
    s2 (ones (a+1)*ones (a+1+d))=a+1+d := by
  have big : 1<(2:ℕ)^(a+1) := Nat.one_lt_two_pow (by omega)
  have pd := Nat.two_pow_pos d
  have low : 1+2^(a+1)*ones d < 2^(a+1+d) := by
    rw [pow_add (2:ℕ) (a+1) d]
    unfold ones
    have := Nat.sub_add_cancel (show 1≤2^d by omega)
    have eq := congrArg (fun n : ℕ => 2^(a+1)*n) this
    simp only [Nat.mul_add,Nat.mul_one] at eq
    omega
  rw [prod_split,separated_weight low,separated_weight big,double_weight,weight_ones,weight_ones]
  change 1+d+a=a+1+d
  omega

/-- A product of two nonempty runs of binary ones has the wider input weight. -/
theorem ones_product {u v : ℕ} (hu : 0<u) (hv : 0<v) :
    s2 (ones u*ones v)=max u v := by
  rcases le_total u v with h|h
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (prod_ordered a d).trans (max_eq_right h).symm
  · rw [mul_comm,max_comm]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (prod_ordered a d).trans (max_eq_right h).symm

theorem ones_square {u : ℕ} (hu : 0<u) : s2 (ones u^2)=u := by
  simpa [pow_two] using ones_product hu hu

end FourteenRuns
#print axioms FourteenRuns.ones_product
