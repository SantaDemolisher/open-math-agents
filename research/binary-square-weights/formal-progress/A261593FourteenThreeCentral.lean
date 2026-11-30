import A261593FourteenThreeGap
import A261593FourteenMixedProducts
import A261593FourteenLargeC

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight A261593Residual A261593FourteenPair

private def noMiddleOrRight (c : ℕ) : Bool :=
  (List.range 26).all fun t =>
    let b := (2^t-3)/c
    let b' := 2^t-c^2
    decide ((3+b*c≠2^t ∨ s2 b≠8 ∨ s2 (3*b)≠4) ∧
      (c^2+b'≠2^t ∨ s2 b'≠8 ∨ s2 (3*b')≠4))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 16000 in
private theorem fixed_nor (i : Fin 26) :
    ((List.range 26).all fun j => noMiddleOrRight (1+2^(i:ℕ)+2^j))=true := by
  fin_cases i <;> decide +kernel

private theorem product4_three_bits {B C : ℕ} (ob : Odd B) (oc : Odd C) (wb : s2 B=8) (wc : s2 C=3)
    (prod : s2 (3*B)=4) (ok : compatible 3 B C 1) : False := by
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  obtain ⟨u,v,z,_,budget⟩ := ok
  unfold outerWeight mixedWeight at budget
  simp only [one_pow,mul_one,show s2 1=1 by decide,show s2 (3^2)=2 by decide,wc,prod] at budget
  have M := oddFloor_le (ob.pow (n:=2)) ((show Odd 3 by decide).mul oc) u
  have N := oddFloor_le (show Odd 3 by decide) (ob.mul oc) v
  have R := oddFloor_le (oc.pow (n:=2)) ob z
  have unit : s2 (3+B*C)=1 ∨ s2 (C^2+B)=1 := by
    unfold oddFloor at M N R
    split at M <;> split at N <;> split at R <;> omega
  obtain ⟨i,j,pi,pj,form⟩ := odd_weight_three_form oc wc
  have low {t : ℕ} (lt : C < 2^t) (le : t ≤ 25) :
      noMiddleOrRight C=true := by
    have big : 2^j < C := by
      rw [form]
      have : 0 < (2:ℕ)^i := by positivity
      omega
    have cut : j < 26 := by
      by_contra! b
      have e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show t ≤ j by omega)
      omega
    have row := fixed_nor ⟨i,by omega⟩
    simpa only [form] using List.all_eq_true.mp row j (List.mem_range.mpr cut)
  rcases unit with H|H
  · obtain ⟨t,et⟩ := (weight_one_iff _).mp H
    have w := complement_weight_equation (by decide : 0 < 3) (show B*C+3=2^t by omega)
    have ub := weight_mul_le B C
    rw [wb,wc] at ub
    have z : s2 (3-1)=1 := by decide
    have cap : t ≤ 25 := by omega
    have lt : C < 2^t := by have := Nat.le_mul_of_pos_left C pb; omega
    have tab := low lt cap
    have h := of_decide_eq_true (List.all_eq_true.mp tab t (List.mem_range.mpr (by omega)))
    have quotient : (2^t-3)/C=B := by rw [←et,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ pc]
    simp only [quotient] at h
    omega
  · obtain ⟨t,et⟩ := (weight_one_iff _).mp H
    have w := complement_weight_equation pb et
    have ub := weight_mul_le C C
    rw [←pow_two] at ub
    have pred := weight_pred_of_odd ob
    rw [wb] at pred
    have cap : t ≤ 25 := by rw [wc] at ub; omega
    have lt : C < 2^t := by nlinarith
    have tab := low lt cap
    have h := of_decide_eq_true (List.all_eq_true.mp tab t (List.mem_range.mpr (by omega)))
    have quotient : 2^t-C^2=B := by omega
    simp only [quotient] at h
    omega

private def noSingles (A B : ℕ) : Bool :=
  noLinearPower A (B^2) 3 && noLinearPower B A 3 && noSquarePower B 3

private def pairChecks : Bool :=
  rows.all fun p => decide (s2 p.1+s2 p.2≠10) || noSingles p.1 p.2

private def tripleChecks : Bool :=
  ([3,5,7,9,17,23,33,65,129,257,513] : List ℕ).all fun a =>
    (threeRows a).all fun b => decide (s2 a+s2 b≠10) || noSingles a b

set_option maxRecDepth 16000 in
private theorem pair_checked : pairChecks=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem triple_checked : tripleChecks=true := by decide +kernel

private theorem singleParts {A B C : ℕ} (pa : 0 < A) (pb : 0 < B) (wc : s2 C=3)
    (cert : noSingles A B=true) :
    s2 (B^2+A*C)≠1 ∧ s2 (A+B*C)≠1 ∧ s2 (C^2+B)≠1 := by
  simp only [noSingles,Bool.and_eq_true] at cert
  exact ⟨noLinearPower_sound pa (by positivity) wc cert.1.1,
    noLinearPower_sound pb pa wc cert.1.2,noSquarePower_sound pb wc cert.2⟩

theorem one_endpoint_three_C {A B C : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C)
    (input : s2 A+s2 B+s2 C+1=14) (ok : compatible A B C 1) (wc : s2 C=3) : False := by
  obtain ⟨ha,hb,_,_⟩ := one_endpoint oa ob oc input ok
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have aH : 1 < A := by by_contra! k; interval_cases A <;> contradiction
  have bH : 1 < B := by by_contra! k; interval_cases B <;> contradiction
  have aa := weight_product_ge_two ha pa
  rw [←pow_two] at aa
  have ab := weight_product_ge_two ha pb
  have copy := ok
  obtain ⟨u,v,z,eq,budget⟩ := copy
  have cost := outer_budget oa ob oc (show Odd 1 by decide) ok
  simp only [outerWeight,one_pow,mul_one,show s2 1=1 by decide,wc] at cost budget
  have U := oddFloor_le (ob.pow (n:=2)) (oa.mul oc) u
  have V := oddFloor_le oa (ob.mul oc) v
  have Z := oddFloor_le (oc.pow (n:=2)) ob z
  unfold mixedWeight at budget
  simp only [mul_one] at budget
  rcases (show s2 (A*B)=2 ∨ s2 (A*B)=3 ∨ s2 (A*B)=4 by omega) with p2|p3|p4
  · have row := pair_cover oa ob aH bH (by omega) p2 (by omega)
    have ck := List.all_eq_true.mp pair_checked (A,B) row
    change (decide (s2 A+s2 B≠10) || noSingles A B)=true at ck
    rw [Bool.or_eq_true,decide_eq_true_eq] at ck
    obtain ⟨M,N,R⟩ := singleParts pa pb wc (ck.resolve_left (by omega))
    simp only [oddFloor,M,N,R,if_false] at U V Z
    obtain rfl := (odd_square_weight_two_iff oa).mp (show s2 (A^2)=2 by omega)
    obtain ⟨j,jb,jw⟩ := odd_binomial_weight_two (h:=1) (by decide) ob p2
    have w3 : s2 3=2 := by decide
    have je : j=7 := by omega
    have eb : B=10923 := by rw [jb,je]; decide
    rw [eb,show s2 (3^2)=2 by decide,show s2 (3*10923)=2 by decide] at budget
    have stronger := three_gap_budget oc wc u
    rw [eb] at V Z
    omega
  · rcases triple_product_cover oa ob ha (by omega) p3 (by omega) with row|⟨rfl,sw⟩
    · have roots : A∈([3,5,7,9,17,23,33,65,129,257,513] : List ℕ) := by
        unfold threeRows at row
        split at row <;> simp_all
      have ck := List.all_eq_true.mp (List.all_eq_true.mp triple_checked A roots) B row
      change (decide (s2 A+s2 B≠10) || noSingles A B)=true at ck
      rw [Bool.or_eq_true,decide_eq_true_eq] at ck
      obtain ⟨M,N,R⟩ := singleParts pa pb wc (ck.resolve_left (by omega))
      simp only [oddFloor,M,N,R,if_false] at U V Z
      omega
    · omega
  · obtain rfl := (odd_square_weight_two_iff oa).mp (show s2 (A^2)=2 by omega)
    have w3 : s2 3=2 := by decide
    exact product4_three_bits ob oc (by omega) wc p4 ok

end A261593Fourteen
#print axioms A261593Fourteen.one_endpoint_three_C
