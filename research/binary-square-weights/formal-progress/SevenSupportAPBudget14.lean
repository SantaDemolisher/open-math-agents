import A261593ThreeAP

namespace SevenSupportAPBudget14

open A261593Weight OMA.S_oeis_a261593

def squareWeight (a0 a1 a2 a3 a4 a5 a6 : ℕ) : ℕ :=
  s2 (a0^2) +
  s2 (2*a0*a1) +
  s2 (2*a0*a2+a1^2) +
  s2 (2*a0*a3+2*a1*a2) +
  s2 (2*a0*a4+2*a1*a3+a2^2) +
  s2 (2*a0*a5+2*a1*a4+2*a2*a3) +
  s2 (2*a0*a6+2*a1*a5+2*a2*a4+a3^2) +
  s2 (2*a1*a6+2*a2*a5+2*a3*a4) +
  s2 (2*a2*a6+2*a3*a5+a4^2) +
  s2 (2*a3*a6+2*a4*a5) +
  s2 (2*a4*a6+a5^2) +
  s2 (2*a5*a6) +
  s2 (a6^2)

theorem endpoints {a0 a1 a2 a3 a4 a5 a6 : ℕ}
    (p0 : 0<a0) (p1 : 0<a1) (p2 : 0<a2) (p3 : 0<a3) (p4 : 0<a4) (p5 : 0<a5) (p6 : 0<a6)
    (output : squareWeight a0 a1 a2 a3 a4 a5 a6=14) :
    s2 a0=1 ∧ s2 a6=1 ∧ s2 a1+s2 a5≤3 := by
  unfold squareWeight at output
  have b0 : 1 ≤ s2 (a0^2) := weight_pos_of_pos (by positivity)
  have b1 : 1 ≤ s2 (2*a0*a1) := weight_pos_of_pos (by positivity)
  have b2 : 1 ≤ s2 (2*a0*a2+a1^2) := weight_pos_of_pos (by positivity)
  have b3 : 1 ≤ s2 (2*a0*a3+2*a1*a2) := weight_pos_of_pos (by positivity)
  have b4 : 1 ≤ s2 (2*a0*a4+2*a1*a3+a2^2) := weight_pos_of_pos (by positivity)
  have b5 : 1 ≤ s2 (2*a0*a5+2*a1*a4+2*a2*a3) := weight_pos_of_pos (by positivity)
  have b6 : 1 ≤ s2 (2*a0*a6+2*a1*a5+2*a2*a4+a3^2) := weight_pos_of_pos (by positivity)
  have b7 : 1 ≤ s2 (2*a1*a6+2*a2*a5+2*a3*a4) := weight_pos_of_pos (by positivity)
  have b8 : 1 ≤ s2 (2*a2*a6+2*a3*a5+a4^2) := weight_pos_of_pos (by positivity)
  have b9 : 1 ≤ s2 (2*a3*a6+2*a4*a5) := weight_pos_of_pos (by positivity)
  have b10 : 1 ≤ s2 (2*a4*a6+a5^2) := weight_pos_of_pos (by positivity)
  have b11 : 1 ≤ s2 (2*a5*a6) := weight_pos_of_pos (by positivity)
  have b12 : 1 ≤ s2 (a6^2) := weight_pos_of_pos (by positivity)
  have budget : s2 (a0^2)+s2 (2*a0*a1)+s2 (2*a5*a6)+s2 (a6^2) ≤ 5 := by omega
  rw [show ∀ a b : ℕ, 2*a*b=2*(a*b) by intros; ring,double_weight] at b1 b11
  simp only [show ∀ a b : ℕ, 2*a*b=2*(a*b) by intros; ring,double_weight,pow_two] at budget
  have end0 : s2 a0=1 := by
    by_contra h
    have hx := (weight_mul_one_iff a0 a0).mp
    have hy := (weight_mul_one_iff a0 a1).mp
    have nx : s2 (a0*a0)≠1 := fun hw => h (hx hw).1
    have ny : s2 (a0*a1)≠1 := fun hw => h (hy hw).1
    have hs : 0<s2 (a0*a0) := weight_pos_of_pos (by positivity)
    have ho : 0<s2 (a6*a6) := weight_pos_of_pos (by positivity)
    omega
  have end6 : s2 a6=1 := by
    by_contra h
    have hx := (weight_mul_one_iff a6 a6).mp
    have hy := (weight_mul_one_iff a5 a6).mp
    have nx : s2 (a6*a6)≠1 := fun hw => h (hx hw).1
    have ny : s2 (a5*a6)≠1 := fun hw => h (hy hw).2
    have hs : 0<s2 (a6*a6) := weight_pos_of_pos (by positivity)
    have ho : 0<s2 (a0*a0) := weight_pos_of_pos (by positivity)
    omega
  have w0 := weight_mul_of_one end0 a1
  have w6 := weight_mul_of_one end6 a5
  rw [mul_comm a6 a5] at w6
  have q0 := (weight_mul_one_iff a0 a0).mpr ⟨end0,end0⟩
  have q6 := (weight_mul_one_iff a6 a6).mpr ⟨end6,end6⟩
  exact ⟨end0,end6,by omega⟩

end SevenSupportAPBudget14
