import A261593FourteenAP

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

theorem middle_surplus {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    4 ≤ s2 (b^2+2*a*c)+s2 (a*d+b*c)+s2 (c^2+2*b*d) := by
  let m := s2 (b^2+2*a*c)
  let n := s2 (a*d+b*c)
  let p := s2 (c^2+2*b*d)
  have pm : 0 < m := weight_pos_of_pos (by positivity)
  have pn : 0 < n := weight_pos_of_pos (by positivity)
  have pp : 0 < p := weight_pos_of_pos (by positivity)
  change 4 ≤ m+n+p
  by_contra! h
  have m1 : s2 (b^2+2*a*c)=1 := show m=1 by omega
  have n1 : s2 (a*d+b*c)=1 := show n=1 by omega
  have p1 : s2 (c^2+2*b*d)=1 := show p=1 by omega
  obtain ⟨i,A,oA,rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  obtain ⟨j,B,oB,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
  obtain ⟨l,C,oC,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
  obtain ⟨q,D,oD,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have e1 := ((square_and_cross_simple oA oB oC).mp m1).1
  have e2 := ((square_and_cross_simple oB oC oD).mp p1).1
  have eq : (2^i*A)*(2^q*D)+(2^j*B)*(2^l*C) =
      2^(i+q)*(A*D)+2^(j+l)*(B*C) := by rw [pow_add,pow_add]; ring
  rw [eq] at n1
  have e3 := ((simple_sum_odd_parts (oA.mul oD) (oB.mul oC)).mp n1).1
  omega


private theorem shift_pos {x y : ℕ} (hx : 0 < x) (z : ℤ) : 0 < shiftWeight x y z := by
  unfold shiftWeight
  exact weight_pos_of_pos (by positivity)

theorem shift_simple {x y : ℕ} (ox : Odd x) (oy : Odd y) (z : ℤ)
    (h : shiftWeight x y z=1) : z=0 ∧ s2 (x+y)=1 := by
  have e := (simple_sum_odd_parts ox oy).mp h
  exact ⟨by omega,e.2⟩

theorem mixed_lower {A B C D : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    {u v z : ℤ} (eq : u+v+z= -2) : 4 ≤ mixedWeight A B C D u v z := by
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have pd : 0 < D := by have := Nat.odd_iff.mp od; omega
  let m := shiftWeight (B^2) (A*C) u
  let n := shiftWeight (A*D) (B*C) v
  let r := shiftWeight (C^2) (B*D) z
  have pm : 0 < m := shift_pos (by positivity) u
  have pn : 0 < n := shift_pos (by positivity) v
  have pr : 0 < r := shift_pos (by positivity) z
  change 4 ≤ m+n+r
  by_contra! bad
  have U := (shift_simple (ob.pow) (oa.mul oc) u (show m=1 by omega)).1
  have V := (shift_simple (oa.mul od) (ob.mul oc) v (show n=1 by omega)).1
  have Z := (shift_simple (oc.pow) (ob.mul od) z (show r=1 by omega)).1
  omega

theorem outer_budget {A B C D : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    (ok : compatible A B C D) : outerWeight A B C D ≤ 10 := by
  obtain ⟨u,v,z,eq,budget⟩ := ok
  have h := mixed_lower oa ob oc od eq
  omega

theorem one_endpoint {A B C : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C)
    (hin : s2 A+s2 B+s2 C+1=14) (ok : compatible A B C 1) :
    1 < s2 A ∧ 1 < s2 B ∧ s2 C ≤ 5 ∧ s2 (A^2)+s2 (A*B) ≤ 8 := by
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have wa := weight_pos_of_pos pa
  have wb := weight_pos_of_pos pb
  have wc := weight_pos_of_pos pc
  have hh := outer_budget oa ob oc (show Odd 1 by decide) ok
  simp only [outerWeight,mul_one,one_pow,show s2 1=1 by decide] at hh
  have pureA : s2 A≠1 := by
    intro h
    obtain rfl := (odd_weight_one_iff oa).mp h
    simp only [one_mul,one_pow,show s2 1=1 by decide] at hin hh
    omega
  have square := weight_product_ge_two (show 1 < s2 A by omega) pa
  rw [←pow_two] at square
  have pureB : s2 B≠1 := by
    intro h
    obtain rfl := (odd_weight_one_iff ob).mp h
    simp only [mul_one,show s2 1=1 by decide] at hin hh
    omega
  have prod := weight_product_ge_two (show 1 < s2 A by omega) pb
  omega

theorem two_endpoints {A B C D : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    (ha : 1 < s2 A) (hd : 1 < s2 D) (ok : compatible A B C D) :
    s2 (A^2)+s2 (D^2) ≤ 6 ∧ s2 (A*B)+s2 (C*D) ≤ 6 ∧
    (A=3 ∨ D=3 ∨ (s2 (A^2)=3 ∧ s2 (D^2)=3 ∧ s2 (A*B)=2 ∧ s2 (C*D)=2)) := by
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have pd : 0 < D := by have := Nat.odd_iff.mp od; omega
  have aa := weight_product_ge_two ha pa
  have ab := weight_product_ge_two ha pb
  have cd := weight_product_ge_two hd pc
  have dd := weight_product_ge_two hd pd
  rw [←pow_two] at aa dd
  rw [mul_comm] at cd
  have cost := outer_budget oa ob oc od ok
  unfold outerWeight at cost
  have A3 := (odd_square_weight_two_iff oa).mp
  have D3 := (odd_square_weight_two_iff od).mp
  omega

end A261593Fourteen
#print axioms A261593Fourteen.two_endpoints
#print axioms A261593Fourteen.one_endpoint
