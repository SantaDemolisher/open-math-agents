import A261593FourteenTwoSimple
import A261593FourteenTwoGap

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight A261593FourteenPair

private def goodB (b : ℕ) : Bool := decide (s2 b≠9 ∨ s2 (3*b)≠4)
private def oneFixed (s : ℕ) : Bool :=
  let c := 1+2^s
  (List.range 86).all fun t =>
    let b1 := Nat.sqrt (2^t-3*c)
    let b2 := (2^t-3)/c
    let b3 := 2^t-c^2
    ((decide (b1^2+3*c≠2^t) || goodB b1) &&
     (decide (3+b2*c≠2^t) || goodB b2) &&
     (decide (c^2+b3≠2^t) || goodB b3))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
private theorem all_s (s : Fin 86) : oneFixed s=true := by
  fin_cases s <;> decide +kernel

private theorem fixed_four_two {B C : ℕ} (ob : Odd B) (oc : Odd C) (wb : s2 B=9) (wc : s2 C=2)
    (prod : s2 (3*B)=4) (ok : compatible 3 B C 1) : False := by
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  obtain ⟨u,v,z,_,budget⟩ := ok
  unfold outerWeight mixedWeight at budget
  simp only [one_pow,mul_one,show s2 1=1 by decide,show s2 (3^2)=2 by decide,wc,prod] at budget
  have M := oddFloor_le (ob.pow (n:=2)) ((show Odd 3 by decide).mul oc) u
  have N := oddFloor_le (show Odd 3 by decide) (ob.mul oc) v
  have R := oddFloor_le (oc.pow (n:=2)) ob z
  have single : s2 (B^2+3*C)=1 ∨ s2 (3+B*C)=1 ∨ s2 (C^2+B)=1 := by
    unfold oddFloor at M N R
    split at M <;> split at N <;> split at R <;> omega
  obtain ⟨s,eqC⟩ := odd_weight_two_form oc wc
  have verify {t : ℕ} (cap : t < 86) (lt : C < 2^t) :
      let b1 := Nat.sqrt (2^t-3*C)
      let b2 := (2^t-3)/C
      let b3 := 2^t-C^2
      ((b1^2+3*C≠2^t ∨ goodB b1=true) ∧ (3+b2*C≠2^t ∨ goodB b2=true)) ∧
      (C^2+b3≠2^t ∨ goodB b3=true) := by
    have sl : s < 86 := by
      by_contra! big
      have ge := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show t ≤ s by omega)
      omega
    have tab := List.all_eq_true.mp (all_s ⟨s,sl⟩) t (List.mem_range.mpr cap)
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at tab
    simpa only [eqC] using tab
  have notgood : goodB B≠true := by simp [goodB,wb,prod]
  rcases single with m|n|r
  · obtain ⟨t,eq⟩ := (weight_one_iff _).mp m
    have a := complement_weight_equation (a:=3*C) (u:=B^2) (by positivity) (by omega : 3*C+B^2=2^t)
    have p := weight_pred_of_odd (ob.pow (n:=2))
    have sq := weight_mul_le B B
    rw [←pow_two] at sq
    rw [wb] at sq
    have cz := weight_mul_le 3 C
    rw [wc,show s2 3=2 by decide] at cz
    have chk := (verify (show t < 86 by omega) (show C < 2^t by nlinarith)).1.1
    have undo : Nat.sqrt (2^t-3*C)=B := by rw [←eq,Nat.add_sub_cancel,Nat.sqrt_eq']
    rw [undo] at chk
    exact notgood (chk.resolve_left (not_not.mpr eq))
  · obtain ⟨t,eq⟩ := (weight_one_iff _).mp n
    have a := complement_weight_equation (a:=B*C) (by decide : 0 < 3) (by omega : B*C+3=2^t)
    have cz := weight_mul_le B C
    rw [wc,wb] at cz
    have one : s2 (3-1)=1 := by decide
    have chk := (verify (show t < 86 by omega) (show C < 2^t by have := Nat.le_mul_of_pos_left C pb; omega)).1.2
    have undo : (2^t-3)/C=B := by rw [←eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ pc]
    rw [undo] at chk
    exact notgood (chk.resolve_left (not_not.mpr eq))
  · obtain ⟨t,eq⟩ := (weight_one_iff _).mp r
    have a := complement_weight_equation pb eq
    have z := weight_pred_of_odd ob
    have cz := weight_mul_le C C
    rw [←pow_two] at cz
    rw [wc] at cz
    have chk := (verify (show t < 86 by omega) (show C < 2^t by nlinarith)).2
    have undo : 2^t-C^2=B := by omega
    rw [undo] at chk
    exact notgood (chk.resolve_left (not_not.mpr eq))

private def cheapTwo (a b : ℕ) : Bool :=
  decide (s2 a+s2 b≠11 ∨ 6 < s2 (a^2)+s2 (a*b)) ||
    decide ((a,b)∈twoGapRows) ||
    (decide (s2 (a^2)+s2 (a*b)=6) &&
      noLinearPower a (b^2) 2 && noLinearPower b a 2 && noSquarePower b 2)

set_option maxRecDepth 20000 in
private theorem twoRows : (rows.all fun p => cheapTwo p.1 p.2)=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem threeRowsChecked :
    (([3,5,7,9,17,23,33,65,129,257,513] : List ℕ).all fun a =>
      (threeRows a).all fun b => cheapTwo a b)=true := by decide +kernel

theorem one_endpoint_two_C {A B C : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C)
    (input : s2 A+s2 B+s2 C+1=14) (ok : compatible A B C 1) (wc : s2 C=2) : False := by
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
  by_cases full : s2 (A^2)+s2 (A*B)=7
  · exact two_simple_end oa ob oc input ok (by omega) (by omega)
  have finish (h : cheapTwo A B=true) : False := by
    simp only [cheapTwo,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with (h|h)|⟨⟨⟨s,m⟩,n⟩,r⟩
    · omega
    · exact two_gap_budget oa ob oc wc h ok
    · exact noSimple_fixed oa ob oc pa pb wc m n r (show mixedWeight A B C 1 u v z ≤ 5 by omega)
  rcases (show s2 (A*B)=2 ∨ s2 (A*B)=3 ∨ s2 (A*B)=4 by omega) with p2|p3|p4
  · have row := pair_cover oa ob aH bH (by omega) p2 (by omega)
    exact finish (List.all_eq_true.mp twoRows (A,B) row)
  · rcases triple_product_cover oa ob ha (by omega) p3 (by omega) with row|⟨rfl,sw⟩
    · have roots : A∈([3,5,7,9,17,23,33,65,129,257,513] : List ℕ) := by
        unfold threeRows at row
        split at row <;> simp_all
      exact finish (List.all_eq_true.mp (List.all_eq_true.mp threeRowsChecked A roots) B row)
    · omega
  · obtain rfl := (odd_square_weight_two_iff oa).mp (show s2 (A^2)=2 by omega)
    have w3 : s2 3=2 := by decide
    exact fixed_four_two ob oc (by omega) wc p4 ok

end A261593Fourteen
#print axioms A261593Fourteen.one_endpoint_two_C
