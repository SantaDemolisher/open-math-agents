import A261593FourteenShapes
import A261593FiveAPValuations

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight A261593Polynomial Polynomial

/-- Binary weight after giving the first odd summand a signed shift relative to the second. -/
def shiftWeight (x y : ℕ) (z : ℤ) : ℕ :=
  s2 (2^z.toNat*x+2^(-z).toNat*y)

theorem relative_weight (x y i j : ℕ) :
    s2 (2^i*x+2^j*y)=shiftWeight x y ((i:ℤ)-j) := by
  by_cases h : j ≤ i
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    have eq : ((j+t:ℕ):ℤ)-j=(t:ℤ) := by omega
    have neg : (-(t:ℤ)).toNat=0 := by omega
    rw [show 2^(j+t)*x+2^j*y=2^j*(2^t*x+y) by rw [pow_add]; ring,weight_shift]
    simp [shiftWeight,eq,neg]
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
    have eq : (i:ℤ)-((i+t:ℕ):ℤ)=-(t:ℤ) := by omega
    have neg : (-(t:ℤ)).toNat=0 := by omega
    rw [show 2^i*x+2^(i+t)*y=2^i*(x+2^t*y) by rw [pow_add]; ring,weight_shift]
    simp [shiftWeight,eq,neg]

def outerWeight (A B C D : ℕ) : ℕ :=
  s2 (A^2)+s2 (A*B)+s2 (C*D)+s2 (D^2)

def mixedWeight (A B C D : ℕ) (u v z : ℤ) : ℕ :=
  shiftWeight (B^2) (A*C) u + shiftWeight (A*D) (B*C) v + shiftWeight (C^2) (B*D) z

def compatible (A B C D : ℕ) : Prop :=
  ∃ u v z : ℤ, u+v+z= -2 ∧ outerWeight A B C D+mixedWeight A B C D u v z=14

theorem ap_normal {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hin : s2 a+s2 b+s2 c+s2 d=14) (hout : fourAPWeight a b c d=14) :
    ∃ A B C D : ℕ, Odd A ∧ Odd B ∧ Odd C ∧ Odd D ∧
      s2 A+s2 B+s2 C+s2 D=14 ∧ compatible A B C D := by
  obtain ⟨i,A,oA,rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  obtain ⟨j,B,oB,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  obtain ⟨k,C,oC,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
  obtain ⟨l,D,oD,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  simp only [weight_shift] at hin
  refine ⟨A,B,C,D,oA,oB,oC,oD,hin,
    ((2*j:ℕ):ℤ)-(i+k+1:ℕ),((i+l:ℕ):ℤ)-(j+k:ℕ),((2*k:ℕ):ℤ)-(j+l+1:ℕ),by omega,?_⟩
  unfold outerWeight mixedWeight
  rw [←relative_weight,←relative_weight,←relative_weight]
  unfold fourAPWeight at hout
  have M : (2^j*B)^2+2*(2^i*A)*(2^k*C)=2^(2*j)*B^2+2^(i+k+1)*(A*C) := by
    rw [two_mul j,pow_add (2:ℕ) j j,pow_succ (2:ℕ) (i+k),pow_add (2:ℕ) i k]; ring
  have N : (2^i*A)*(2^l*D)+(2^j*B)*(2^k*C)=2^(i+l)*(A*D)+2^(j+k)*(B*C) := by
    rw [pow_add,pow_add]; ring
  have R : (2^k*C)^2+2*(2^j*B)*(2^l*D)=2^(2*k)*C^2+2^(j+l+1)*(B*D) := by
    rw [two_mul k,pow_add (2:ℕ) k k,pow_succ (2:ℕ) (j+l),pow_add (2:ℕ) j l]; ring
  rw [M,N,R,square_weight_shift,product_weight_shift,product_weight_shift,square_weight_shift] at hout
  omega

end A261593Fourteen
#print axioms A261593Fourteen.ap_normal
