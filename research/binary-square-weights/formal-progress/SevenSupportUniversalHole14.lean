import SevenSupportMinimum14

namespace SevenSupportUniversalHole14

open SevenSupportMinimum14 A261593Weight OMA.S_oeis_a261593

private theorem incompatible {t0 t1 t2 t3 t4 t5 t7 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h8 : tied (t1+t7+1) (t3+t5+1) (t4+t4))
    (h10 : (t3+t7+1)=(t5+t5)) : False := by
  unfold tied at h4 h8
  rcases h4 with h4 | h4 | h4 <;> rcases h8 with h8 | h8 | h8 <;> omega

def squareWeight (a0 a1 a2 a3 a4 a5 a7 : ℕ) : ℕ :=
  s2 (a0^2) +
  s2 (2*a0*a1) +
  s2 (2*a0*a2+a1^2) +
  s2 (2*a0*a3+2*a1*a2) +
  s2 (2*a0*a4+2*a1*a3+a2^2) +
  s2 (2*a0*a5+2*a1*a4+2*a2*a3) +
  s2 (2*a1*a5+2*a2*a4+a3^2) +
  s2 (2*a0*a7+2*a2*a5+2*a3*a4) +
  s2 (2*a1*a7+2*a3*a5+a4^2) +
  s2 (2*a2*a7+2*a4*a5) +
  s2 (2*a3*a7+a5^2) +
  s2 (2*a4*a7) +
  s2 (2*a5*a7) +
  s2 (a7^2)

theorem lower_bound {a0 a1 a2 a3 a4 a5 a7 : ℕ}
    (p0 : 0<a0) (p1 : 0<a1) (p2 : 0<a2) (p3 : 0<a3) (p4 : 0<a4) (p5 : 0<a5) (p7 : 0<a7) :
    15 ≤ squareWeight a0 a1 a2 a3 a4 a5 a7 := by
  by_contra! small
  unfold squareWeight at small
  have b0 : 1 ≤ s2 (a0^2) := weight_pos_of_pos (by positivity)
  have b1 : 1 ≤ s2 (2*a0*a1) := weight_pos_of_pos (by positivity)
  have b2 : 1 ≤ s2 (2*a0*a2+a1^2) := weight_pos_of_pos (by positivity)
  have b3 : 1 ≤ s2 (2*a0*a3+2*a1*a2) := weight_pos_of_pos (by positivity)
  have b4 : 1 ≤ s2 (2*a0*a4+2*a1*a3+a2^2) := weight_pos_of_pos (by positivity)
  have b5 : 1 ≤ s2 (2*a0*a5+2*a1*a4+2*a2*a3) := weight_pos_of_pos (by positivity)
  have b6 : 1 ≤ s2 (2*a1*a5+2*a2*a4+a3^2) := weight_pos_of_pos (by positivity)
  have b7 : 1 ≤ s2 (2*a0*a7+2*a2*a5+2*a3*a4) := weight_pos_of_pos (by positivity)
  have b8 : 1 ≤ s2 (2*a1*a7+2*a3*a5+a4^2) := weight_pos_of_pos (by positivity)
  have b9 : 1 ≤ s2 (2*a2*a7+2*a4*a5) := weight_pos_of_pos (by positivity)
  have b10 : 1 ≤ s2 (2*a3*a7+a5^2) := weight_pos_of_pos (by positivity)
  have b11 : 1 ≤ s2 (2*a4*a7) := weight_pos_of_pos (by positivity)
  have b12 : 1 ≤ s2 (2*a5*a7) := weight_pos_of_pos (by positivity)
  have b14 : 1 ≤ s2 (a7^2) := weight_pos_of_pos (by positivity)
  have h2 : s2 (2*a0*a2+a1^2)=1 := by omega
  have h3 : s2 (2*a0*a3+2*a1*a2)=1 := by omega
  have h4 : s2 (2*a0*a4+2*a1*a3+a2^2)=1 := by omega
  have h8 : s2 (2*a1*a7+2*a3*a5+a4^2)=1 := by omega
  have h10 : s2 (2*a3*a7+a5^2)=1 := by omega
  obtain ⟨t0,u0,o0,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p0)
  obtain ⟨t1,u1,o1,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p1)
  obtain ⟨t2,u2,o2,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p2)
  obtain ⟨t3,u3,o3,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p3)
  obtain ⟨t4,u4,o4,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p4)
  obtain ⟨t5,u5,o5,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p5)
  obtain ⟨t7,u7,o7,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p7)
  apply incompatible (t0:=t0) (t1:=t1) (t2:=t2) (t3:=t3) (t4:=t4) (t5:=t5) (t7:=t7)
  · have E : 2*(2^t0*u0)*(2^t2*u2)+(2^t1*u1)^2 = 2^(t0+t2+1)*(u0*u2)+2^(t1+t1)*(u1*u1) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h2
    exact ((simple_sum_odd_parts (o0.mul o2) (o1.mul o1)).mp h2).1
  · have E : 2*(2^t0*u0)*(2^t3*u3)+2*(2^t1*u1)*(2^t2*u2) = 2^(t0+t3+1)*(u0*u3)+2^(t1+t2+1)*(u1*u2) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h3
    exact ((simple_sum_odd_parts (o0.mul o3) (o1.mul o2)).mp h3).1
  · have E : 2*(2^t0*u0)*(2^t4*u4)+2*(2^t1*u1)*(2^t3*u3)+(2^t2*u2)^2 = 2^(t0+t4+1)*(u0*u4)+2^(t1+t3+1)*(u1*u3)+2^(t2+t2)*(u2*u2) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h4
    exact pure_triple (o0.mul o4) (o1.mul o3) (o2.mul o2) h4
  · have E : 2*(2^t1*u1)*(2^t7*u7)+2*(2^t3*u3)*(2^t5*u5)+(2^t4*u4)^2 = 2^(t1+t7+1)*(u1*u7)+2^(t3+t5+1)*(u3*u5)+2^(t4+t4)*(u4*u4) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h8
    exact pure_triple (o1.mul o7) (o3.mul o5) (o4.mul o4) h8
  · have E : 2*(2^t3*u3)*(2^t7*u7)+(2^t5*u5)^2 = 2^(t3+t7+1)*(u3*u7)+2^(t5+t5)*(u5*u5) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h10
    exact ((simple_sum_odd_parts (o3.mul o7) (o5.mul o5)).mp h10).1

end SevenSupportUniversalHole14
