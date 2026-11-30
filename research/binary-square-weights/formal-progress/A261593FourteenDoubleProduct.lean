import A261593FourteenSlotCheck
import A261593FourteenPair
import A261593FourteenPowers
import A261593BinomialResidual

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight A261593FourteenPair

theorem reverse_compatible {A B C D : ℕ} (h : compatible A B C D) : compatible D C B A := by
  obtain ⟨u,v,z,eq,e⟩ := h
  refine ⟨z,v,u,by omega,?_⟩
  unfold outerWeight mixedWeight at e ⊢
  rw [mul_comm D C,mul_comm B A,mul_comm D B,mul_comm D A,mul_comm C B,mul_comm C A]
  omega

def oddFloor (x y : ℕ) : ℕ := if s2 (x+y)=1 then 1 else 2

theorem oddFloor_le {x y : ℕ} (ox : Odd x) (oy : Odd y) (z : ℤ) :
    oddFloor x y ≤ shiftWeight x y z := by
  have pos : 0 < shiftWeight x y z := by
    unfold shiftWeight
    have hx : 0 < x := by have := Nat.odd_iff.mp ox; omega
    exact weight_pos_of_pos (by positivity)
  have h := (shift_simple ox oy z)
  unfold oddFloor
  split <;> omega

def quickTerminal (A B C D : ℕ) : Bool :=
  decide (14 < outerWeight A B C D + oddFloor (B^2) (A*C) + oddFloor (A*D) (B*C) +
    oddFloor (C^2) (B*D)) || terminal 34 A B C D

theorem quickTerminal_sound {A B C D : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    (tab : quickTerminal A B C D=true) : ¬compatible A B C D := by
  simp only [quickTerminal,Bool.or_eq_true,decide_eq_true_eq] at tab
  rcases tab with cost|h
  · rintro ⟨u,v,z,_,e⟩
    have U := oddFloor_le (ob.pow (n:=2)) (oa.mul oc) u
    have V := oddFloor_le (oa.mul od) (ob.mul oc) v
    have Z := oddFloor_le (oc.pow (n:=2)) (ob.mul od) z
    unfold mixedWeight at e
    omega
  · exact terminal_sound h

private def bothRows : Bool :=
  rows.all fun p => rows.all fun q =>
    decide (s2 p.1+s2 p.2+s2 q.2+s2 q.1≠14 ∨ 10 < outerWeight p.1 p.2 q.2 q.1) ||
      quickTerminal p.1 p.2 q.2 q.1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem both_verified : bothRows=true := by decide +kernel

private theorem two_listed {A B C D : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    (wc : s2 A+s2 B+s2 C+s2 D=14) (left : (A,B)∈rows) (right : (D,C)∈rows) :
    ¬compatible A B C D := by
  intro ok
  have bound := outer_budget oa ob oc od ok
  have tab := List.all_eq_true.mp (List.all_eq_true.mp both_verified (A,B) left) (D,C) right
  change (decide (s2 A+s2 B+s2 C+s2 D≠14 ∨ 10 < outerWeight A B C D) || quickTerminal A B C D)=true at tab
  simp only [Bool.or_eq_true,decide_eq_true_eq] at tab
  exact (quickTerminal_sound oa ob oc od (tab.resolve_left (by omega))) ok

private def singleRow : Bool :=
  rows.all fun q => decide (s2 q.1+s2 q.2≠11) ||
    (noLinearPower q.2 1 2 && noLinearPower q.1 q.2 2 &&
      decide (s2 (q.2^2+q.1)≠1) && quickTerminal 3 1 q.2 q.1)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem single_verified : singleRow=true := by decide +kernel

private theorem single_listed {A C D : ℕ} (oa : Odd A) (oc : Odd C) (od : Odd D)
    (wc : s2 D+s2 C=11) (wa : s2 A=2) (hd : 1 < s2 D) (prod : s2 (C*D)=2)
    (right : (D,C)∈rows) : ¬compatible A 1 C D := by
  intro ok
  have tab := List.all_eq_true.mp single_verified (D,C) right
  change (decide (s2 D+s2 C≠11) || (noLinearPower C 1 2 && noLinearPower D C 2 &&
      decide (s2 (C^2+D)≠1) && quickTerminal 3 1 C D))=true at tab
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at tab
  obtain ⟨⟨⟨M,N⟩,R⟩,three⟩ := tab.resolve_left (by omega)
  by_cases triv : A=3
  · subst A
    exact (quickTerminal_sound oa (by decide) oc od three) ok
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have pd : 0 < D := by have := Nat.odd_iff.mp od; omega
  have aa := weight_product_ge_two (show 1 < s2 A by omega) pa
  have dd := weight_product_ge_two hd pd
  rw [←pow_two] at aa dd
  have ne := (odd_square_weight_two_iff oa).mp
  have ge : 3 ≤ s2 (A^2) := by omega
  obtain ⟨u,v,z,_,budget⟩ := ok
  unfold outerWeight mixedWeight at budget
  simp only [mul_one,one_mul,one_pow,wa,prod] at budget
  have U := oddFloor_le (show Odd 1 by decide) (oa.mul oc) u
  have V := oddFloor_le (oa.mul od) oc v
  have Z := oddFloor_le (oc.pow (n:=2)) od z
  have noM := noLinearPower_sound pc (by decide : 0 < 1) wa M
  have noN := noLinearPower_sound pd pc wa N
  rw [mul_comm C A] at noM
  rw [mul_comm D A,add_comm] at noN
  simp only [oddFloor,noM,noN,R,if_false] at U V Z
  omega

theorem double_products_impossible {A B C D : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    (ha : 1 < s2 A) (hd : 1 < s2 D) (left : s2 (A*B)=2) (right : s2 (C*D)=2)
    (input : s2 A+s2 B+s2 C+s2 D=14) (ok : compatible A B C D) : False := by
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have pd : 0 < D := by have := Nat.odd_iff.mp od; omega
  have wa := weight_pos_of_pos pa
  have wb := weight_pos_of_pos pb
  have wc := weight_pos_of_pos pc
  have wd := weight_pos_of_pos pd
  have aHeavy : 1 < A := by by_contra! k; interval_cases A <;> contradiction
  have dHeavy : 1 < D := by by_contra! k; interval_cases D <;> contradiction
  have aa := weight_product_ge_two ha pa
  have dd := weight_product_ge_two hd pd
  rw [←pow_two] at aa dd
  have sq := (two_endpoints oa ob oc od ha hd ok).1
  have rev : s2 (D*C)=2 := by rwa [mul_comm]
  by_cases pureB : B=1
  · subst B
    rw [mul_one] at left
    simp only [show s2 1=1 by decide] at input
    have cHeavy : 1 < C := by
      by_contra! k
      have ce : C=1 := by omega
      simp only [ce,one_mul,show s2 1=1 by decide] at right input
      omega
    have r := pair_cover od oc dHeavy cHeavy (by omega) rev (by omega)
    exact single_listed oa oc od (by omega) left hd right r ok
  · have l := pair_cover oa ob aHeavy (by omega) (by omega) left (by omega)
    by_cases pureC : C=1
    · subst C
      rw [one_mul] at right
      simp only [show s2 1=1 by decide] at input
      exact single_listed od ob oa (by omega) right ha (by rwa [mul_comm]) l (reverse_compatible ok)
    · have r := pair_cover od oc dHeavy (by omega) (by omega) rev (by omega)
      exact two_listed oa ob oc od input l r ok

end A261593Fourteen
#print axioms A261593Fourteen.double_products_impossible
