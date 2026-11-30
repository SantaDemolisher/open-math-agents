import SevenSupportMinimumCases14
import SevenSupportAPBudget14

namespace SevenSupportUniversalAP14

open A261593Weight OMA.S_oeis_a261593 SevenSupportMinimum14 SevenSupportAPBudget14

private theorem budget_contradiction {t0 t1 t2 t3 t4 t5 t6 w2 w3 w4 w5 w7 w8 w9 w10 : ℕ}
    (p2 : 1≤w2) (p3 : 1≤w3) (p4 : 1≤w4) (p5 : 1≤w5) (p7 : 1≤w7) (p8 : 1≤w8) (p9 : 1≤w9) (p10 : 1≤w10)
    (bound : w2+w3+w4+w5+w7+w8+w9+w10≤9)
    (l2 : w2=1 → (t0+t2+1)=(t1+t1))
    (l3 : w3=1 → (t0+t3+1)=(t1+t2+1))
    (l4 : w4=1 → tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (l5 : w5=1 → tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (l7 : w7=1 → tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (l8 : w8=1 → tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (l9 : w9=1 → (t3+t6+1)=(t4+t5+1))
    (l10 : w10=1 → (t4+t6+1)=(t5+t5)) : False := by
  by_cases n2 : 2≤w2
  · exact except2 (l3 (by omega)) (l4 (by omega)) (l5 (by omega)) (l7 (by omega)) (l8 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n3 : 2≤w3
  · exact except3 (l2 (by omega)) (l4 (by omega)) (l5 (by omega)) (l7 (by omega)) (l8 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n4 : 2≤w4
  · exact except4 (l2 (by omega)) (l3 (by omega)) (l5 (by omega)) (l7 (by omega)) (l8 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n5 : 2≤w5
  · exact except5 (l2 (by omega)) (l3 (by omega)) (l4 (by omega)) (l7 (by omega)) (l8 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n7 : 2≤w7
  · exact except7 (l2 (by omega)) (l3 (by omega)) (l4 (by omega)) (l5 (by omega)) (l8 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n8 : 2≤w8
  · exact except8 (l2 (by omega)) (l3 (by omega)) (l4 (by omega)) (l5 (by omega)) (l7 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n9 : 2≤w9
  · exact except9 (l2 (by omega)) (l3 (by omega)) (l4 (by omega)) (l5 (by omega)) (l7 (by omega)) (l8 (by omega)) (l10 (by omega))
  exact except10 (l2 (by omega)) (l3 (by omega)) (l4 (by omega)) (l5 (by omega)) (l7 (by omega)) (l8 (by omega)) (l9 (by omega))

theorem lower_bound {a0 a1 a2 a3 a4 a5 a6 : ℕ}
    (p0 : 0<a0) (p1 : 0<a1) (p2 : 0<a2) (p3 : 0<a3) (p4 : 0<a4) (p5 : 0<a5) (p6 : 0<a6) :
    15 ≤ squareWeight a0 a1 a2 a3 a4 a5 a6 := by
  by_contra! small
  unfold squareWeight at small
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
  have bound : s2 (2*a0*a2+a1^2)+s2 (2*a0*a3+2*a1*a2)+s2 (2*a0*a4+2*a1*a3+a2^2)+s2 (2*a0*a5+2*a1*a4+2*a2*a3)+s2 (2*a1*a6+2*a2*a5+2*a3*a4)+s2 (2*a2*a6+2*a3*a5+a4^2)+s2 (2*a3*a6+2*a4*a5)+s2 (2*a4*a6+a5^2)≤9 := by omega
  obtain ⟨t0,u0,o0,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p0)
  obtain ⟨t1,u1,o1,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p1)
  obtain ⟨t2,u2,o2,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p2)
  obtain ⟨t3,u3,o3,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p3)
  obtain ⟨t4,u4,o4,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p4)
  obtain ⟨t5,u5,o5,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p5)
  obtain ⟨t6,u6,o6,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p6)
  apply budget_contradiction (t0:=t0) (t1:=t1) (t2:=t2) (t3:=t3) (t4:=t4) (t5:=t5) (t6:=t6) b2 b3 b4 b5 b7 b8 b9 b10 bound
  · intro h
    have E : 2*(2^t0*u0)*(2^t2*u2)+(2^t1*u1)^2 = 2^(t0+t2+1)*(u0*u2)+2^(t1+t1)*(u1*u1) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact ((simple_sum_odd_parts (o0.mul o2) (o1.mul o1)).mp h).1
  · intro h
    have E : 2*(2^t0*u0)*(2^t3*u3)+2*(2^t1*u1)*(2^t2*u2) = 2^(t0+t3+1)*(u0*u3)+2^(t1+t2+1)*(u1*u2) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact ((simple_sum_odd_parts (o0.mul o3) (o1.mul o2)).mp h).1
  · intro h
    have E : 2*(2^t0*u0)*(2^t4*u4)+2*(2^t1*u1)*(2^t3*u3)+(2^t2*u2)^2 = 2^(t0+t4+1)*(u0*u4)+2^(t1+t3+1)*(u1*u3)+2^(t2+t2)*(u2*u2) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact pure_triple (o0.mul o4) (o1.mul o3) (o2.mul o2) h
  · intro h
    have E : 2*(2^t0*u0)*(2^t5*u5)+2*(2^t1*u1)*(2^t4*u4)+2*(2^t2*u2)*(2^t3*u3) = 2^(t0+t5+1)*(u0*u5)+2^(t1+t4+1)*(u1*u4)+2^(t2+t3+1)*(u2*u3) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact pure_triple (o0.mul o5) (o1.mul o4) (o2.mul o3) h
  · intro h
    have E : 2*(2^t1*u1)*(2^t6*u6)+2*(2^t2*u2)*(2^t5*u5)+2*(2^t3*u3)*(2^t4*u4) = 2^(t1+t6+1)*(u1*u6)+2^(t2+t5+1)*(u2*u5)+2^(t3+t4+1)*(u3*u4) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact pure_triple (o1.mul o6) (o2.mul o5) (o3.mul o4) h
  · intro h
    have E : 2*(2^t2*u2)*(2^t6*u6)+2*(2^t3*u3)*(2^t5*u5)+(2^t4*u4)^2 = 2^(t2+t6+1)*(u2*u6)+2^(t3+t5+1)*(u3*u5)+2^(t4+t4)*(u4*u4) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact pure_triple (o2.mul o6) (o3.mul o5) (o4.mul o4) h
  · intro h
    have E : 2*(2^t3*u3)*(2^t6*u6)+2*(2^t4*u4)*(2^t5*u5) = 2^(t3+t6+1)*(u3*u6)+2^(t4+t5+1)*(u4*u5) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact ((simple_sum_odd_parts (o3.mul o6) (o4.mul o5)).mp h).1
  · intro h
    have E : 2*(2^t4*u4)*(2^t6*u6)+(2^t5*u5)^2 = 2^(t4+t6+1)*(u4*u6)+2^(t5+t5)*(u5*u5) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact ((simple_sum_odd_parts (o4.mul o6) (o5.mul o5)).mp h).1

end SevenSupportUniversalAP14
