import A261593FourteenPure3Base

namespace A261593ThreeFourteen
open OMA.S_oeis_a261593 A261593Weight

def distinctWeight (a b c : ℕ) :=
  s2 (a^2)+s2 (a*b)+s2 (a*c)+s2 (b^2)+s2 (b*c)+s2 (c^2)

private theorem swap12 (a b c : ℕ) : distinctWeight a b c=distinctWeight b a c := by
  unfold distinctWeight; rw [mul_comm b a]; omega

private theorem swap13 (a b c : ℕ) : distinctWeight a b c=distinctWeight c b a := by
  unfold distinctWeight; rw [mul_comm c b,mul_comm c a,mul_comm b a]; omega

private theorem single_small {a b c : ℕ} (wa : s2 a=1) (pb : 0<b) (pc : 0<c)
    (input : s2 a+s2 b+s2 c=14) : distinctWeight a b c ≠14 := by
  unfold distinctWeight
  rw [pow_two a,weight_mul_of_one wa,weight_mul_of_one wa,weight_mul_of_one wa]
  have h := weight_pos_of_pos (n:=b^2) (by positivity)
  omega

private theorem heavy_large {a b c : ℕ} (oa : Odd a) (ob : Odd b) (oc : Odd c)
    (wa : 5 ≤ s2 a) (wb : 2 ≤ s2 b) (wc : 2 ≤ s2 c)
    (input : s2 a+s2 b+s2 c=14) : distinctWeight a b c ≠14 := by
  intro eq
  unfold distinctWeight at eq
  have pa : 0<a := by have := Nat.odd_iff.mp oa; omega
  have pb : 0<b := by have := Nat.odd_iff.mp ob; omega
  have pc : 0<c := by have := Nat.odd_iff.mp oc; omega
  have aa := weight_product_ge_two (by omega : 1<s2 a) pa
  have ab := weight_product_ge_two (by omega : 1<s2 a) pb
  have ac := weight_product_ge_two (by omega : 1<s2 a) pc
  have bb := weight_product_ge_two (by omega : 1<s2 b) pb
  have bc := weight_product_ge_two (by omega : 1<s2 b) pc
  have cc := weight_product_ge_two (by omega : 1<s2 c) pc
  rw [←pow_two] at aa bb cc
  have ex2 := (odd_square_weight_two_iff oa).mp
  have ex3 := A261593FourteenSparse.root_weight_three oa (by omega : s2 a≤11)
  have w3 : s2 3=2 := by decide
  have low : 4 ≤ s2 (a^2) := by
    by_contra! z
    rcases (show s2 (a^2)=2 ∨ s2 (a^2)=3 by omega) with h|h
    · have E := ex2 h; rw [E,w3] at wa; omega
    · have E := ex3 h; omega
  have eb := (odd_square_weight_two_iff ob).mp (by omega : s2 (b^2)=2)
  have ec := (odd_square_weight_two_iff oc).mp (by omega : s2 (c^2)=2)
  have pr : s2 (3*a)=2 := by rw [mul_comm,←eb]; omega
  rw [eb,ec,w3] at input
  obtain ⟨j,ej,wt⟩ := odd_binomial_weight_two (h:=1) (by decide) oa pr
  have J : j=9 := by omega
  rw [J] at ej
  have bad : 4 < s2 ((alternatingQuotient 1 9)^2) := by decide
  rw [←ej] at bad
  omega

theorem three_distinct_fourteen {a b c : ℕ} (pa : 0<a) (pb : 0<b) (pc : 0<c)
    (input : s2 a+s2 b+s2 c=14) : distinctWeight a b c ≠14 := by
  by_cases sa : s2 a=1
  · exact single_small sa pb pc input
  by_cases sb : s2 b=1
  · rw [swap12]; exact single_small sb pa pc (by omega)
  by_cases sc : s2 c=1
  · rw [swap13]; exact single_small sc pb pa (by omega)
  obtain ⟨i,A,oa,ea⟩ := Nat.exists_eq_two_pow_mul_odd pa.ne'
  obtain ⟨j,B,ob,eb⟩ := Nat.exists_eq_two_pow_mul_odd pb.ne'
  obtain ⟨k,C,oc,ec⟩ := Nat.exists_eq_two_pow_mul_odd pc.ne'
  have wA := weight_pos_of_pos pa
  have wB := weight_pos_of_pos pb
  have wC := weight_pos_of_pos pc
  subst a b c
  simp only [weight_shift] at input sa sb sc wA wB wC
  change distinctWeight _ _ _ ≠14
  simp only [distinctWeight,square_weight_shift,product_weight_shift]
  change distinctWeight A B C ≠14
  by_cases hA : 5≤ s2 A
  · exact heavy_large oa ob oc hA (by omega) (by omega) input
  by_cases hB : 5≤ s2 B
  · rw [swap12]; exact heavy_large ob oa oc hB (by omega) (by omega) (by omega)
  rw [swap13]; exact heavy_large oc ob oa (by omega) (by omega) (by omega) (by omega)

end A261593ThreeFourteen
#print axioms A261593ThreeFourteen.three_distinct_fourteen
