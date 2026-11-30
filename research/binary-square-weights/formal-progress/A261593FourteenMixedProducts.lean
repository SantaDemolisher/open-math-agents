import A261593FourteenDoubleProduct
import A261593FourteenTripleProduct
import A261593FourteenWeightFourProduct

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight A261593FourteenPair

private def roots : List ℕ := [3,5,7,9,17,23,33,65,129,257,513]
private def triplePairs : List (ℕ×ℕ) := roots.flatMap fun a => (threeRows a).map fun b => (a,b)

private theorem triple_mem {a b : ℕ} (h : b∈threeRows a) : (a,b)∈triplePairs := by
  have mem : a∈roots := by
    unfold threeRows at h
    split at h <;> simp_all [roots]
  exact List.mem_flatMap.mpr ⟨a,mem,List.mem_map.mpr ⟨b,h,rfl⟩⟩

private def jointRows (P Q : List (ℕ×ℕ)) : Bool :=
  P.all fun p => Q.all fun q =>
    decide (s2 p.1+s2 p.2+s2 q.2+s2 q.1≠14 ∨ 10 < outerWeight p.1 p.2 q.2 q.1) ||
      quickTerminal p.1 p.2 q.2 q.1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem joint23 : jointRows rows triplePairs=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem joint33 : jointRows (threeRows 3 |>.map (fun b => (3,b))) (threeRows 3 |>.map (fun b => (3,b)))=true := by decide +kernel

private theorem jointReject {A B C D : ℕ} {P Q : List (ℕ×ℕ)}
    (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    (input : s2 A+s2 B+s2 C+s2 D=14) (p : (A,B)∈P) (q : (D,C)∈Q) (tab : jointRows P Q=true) :
    ¬compatible A B C D := by
  intro ok
  have cost := outer_budget oa ob oc od ok
  have all := List.all_eq_true.mp (List.all_eq_true.mp tab (A,B) p) (D,C) q
  change (decide (s2 A+s2 B+s2 C+s2 D≠14 ∨ 10 < outerWeight A B C D) || quickTerminal A B C D)=true at all
  rw [Bool.or_eq_true,decide_eq_true_eq] at all
  exact quickTerminal_sound oa ob oc od (all.resolve_left (by omega)) ok

private theorem square_two_of_four {A D : ℕ} (oa : Odd A) (od : Odd D)
    (ha : 1 < s2 A) (hd : 1 < s2 D) (s : s2 (A^2)+s2 (D^2) ≤ 4) : A=3 ∧ D=3 := by
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pd : 0 < D := by have := Nat.odd_iff.mp od; omega
  have aa := weight_product_ge_two ha pa
  have dd := weight_product_ge_two hd pd
  rw [←pow_two] at aa dd
  exact ⟨(odd_square_weight_two_iff oa).mp (by omega),(odd_square_weight_two_iff od).mp (by omega)⟩

private theorem double_three {A B C D : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    (ha : 1 < s2 A) (hd : 1 < s2 D) (left : s2 (A*B)=3) (right : s2 (C*D)=3)
    (input : s2 A+s2 B+s2 C+s2 D=14) (ok : compatible A B C D) : False := by
  have cost := outer_budget oa ob oc od ok
  unfold outerWeight at cost
  obtain ⟨rfl,rfl⟩ := square_two_of_four oa od ha hd (by omega)
  have w3 : s2 3=2 := by decide
  have pe : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have pf : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have we := weight_pos_of_pos pe
  have wf := weight_pos_of_pos pf
  rw [mul_comm C 3] at right
  have cover (x : ℕ) (ox : Odd x) (lo : s2 x ≤ 9) (pr : s2 (3*x)=3) : x∈threeRows 3 := by
    rcases triple_product_cover oa ox ha (by omega) pr (by decide) with yes|⟨eq,_⟩
    · exact yes
    · rw [←eq] at pr
      contradiction
  exact jointReject oa ob oc od input (List.mem_map.mpr ⟨B,cover B ob (by omega) left,rfl⟩)
    (List.mem_map.mpr ⟨C,cover C oc (by omega) right,rfl⟩) joint33 ok

private def oneTriple : Bool :=
  triplePairs.all fun q => decide (s2 q.1+s2 q.2≠11) ||
    (noLinearPower q.2 1 2 && noLinearPower q.1 q.2 2 && decide (s2 (q.2^2+q.1)≠1))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem oneTriple_verified : oneTriple=true := by decide +kernel

private theorem pure_and_triple {A C D : ℕ} (oa : Odd A) (oc : Odd C) (od : Odd D)
    (wc : s2 D+s2 C=11) (wa : s2 A=2) (hd : 1 < s2 D) (prod : s2 (C*D)=3)
    (right : (D,C)∈triplePairs) : ¬compatible A 1 C D := by
  intro ok
  have tab := List.all_eq_true.mp oneTriple_verified (D,C) right
  change (decide (s2 D+s2 C≠11) || (noLinearPower C 1 2 && noLinearPower D C 2 &&
      decide (s2 (C^2+D)≠1)))=true at tab
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at tab
  obtain ⟨⟨M,N⟩,R⟩ := tab.resolve_left (by omega)
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have pd : 0 < D := by have := Nat.odd_iff.mp od; omega
  have aa := weight_product_ge_two (show 1 < s2 A by omega) pa
  have dd := weight_product_ge_two hd pd
  rw [←pow_two] at aa dd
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

private theorem mixed_23 {A B C D : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    (ha : 1 < s2 A) (hd : 1 < s2 D) (left : s2 (A*B)=2) (right : s2 (C*D)=3)
    (input : s2 A+s2 B+s2 C+s2 D=14) (ok : compatible A B C D) : False := by
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have pd : 0 < D := by have := Nat.odd_iff.mp od; omega
  have wa := weight_pos_of_pos pa
  have wb := weight_pos_of_pos pb
  have wc := weight_pos_of_pos pc
  have aa := weight_product_ge_two ha pa
  have dd := weight_product_ge_two hd pd
  rw [←pow_two] at aa dd
  have cost := outer_budget oa ob oc od ok
  unfold outerWeight at cost
  have rev : s2 (D*C)=3 := by rwa [mul_comm]
  rcases triple_product_cover od oc hd (by omega) rev (by omega) with hit|⟨same,_⟩
  · have r := triple_mem hit
    by_cases unit : B=1
    · subst B
      simp only [mul_one] at left
      simp only [show s2 1=1 by decide] at input
      exact pure_and_triple oa oc od (by omega) left hd right r ok
    · have aheavy : 1 < A := by by_contra! k; interval_cases A <;> contradiction
      have l := pair_cover oa ob aheavy (by omega) (by omega) left (by omega)
      exact jointReject oa ob oc od input l r joint23 ok
  · subst C
    have d3 : D≠3 := by rintro rfl; contradiction
    have cls := (odd_square_weight_two_iff od).mp
    have dsq : 3 ≤ s2 (D^2) := by omega
    obtain ⟨u,v,z,_,budget⟩ := ok
    unfold outerWeight mixedWeight at budget
    have normN : A*D+B*D=D*(A+B) := by ring
    have normR : D^2+B*D=D*(D+B) := by ring
    have n := weight_product_ge_two hd (show 0 < A+B by omega)
    have r := weight_product_ge_two hd (show 0 < D+B by omega)
    have M := oddFloor_le (ob.pow (n:=2)) (oa.mul od) u
    have V := oddFloor_le (oa.mul od) (ob.mul od) v
    have Z := oddFloor_le (od.pow (n:=2)) (ob.mul od) z
    unfold oddFloor at M V Z
    rw [normN,if_neg (by omega)] at V
    rw [normR,if_neg (by omega)] at Z
    split at M <;> omega

theorem heavy_endpoints_impossible {A B C D : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    (ha : 1 < s2 A) (hd : 1 < s2 D) (input : s2 A+s2 B+s2 C+s2 D=14) (ok : compatible A B C D) : False := by
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have ab := weight_product_ge_two ha pb
  have cd := weight_product_ge_two hd pc
  rw [mul_comm] at cd
  have bound := (two_endpoints oa ob oc od ha hd ok).2.1
  have rev := reverse_compatible ok
  have rwgt : s2 D+s2 C+s2 B+s2 A=14 := by omega
  rcases (show (s2 (A*B)=2 ∧ s2 (C*D)=2) ∨ (s2 (A*B)=2 ∧ s2 (C*D)=3) ∨
    (s2 (A*B)=2 ∧ s2 (C*D)=4) ∨ (s2 (A*B)=3 ∧ s2 (C*D)=2) ∨
    (s2 (A*B)=4 ∧ s2 (C*D)=2) ∨ (s2 (A*B)=3 ∧ s2 (C*D)=3) by omega) with
    ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact double_products_impossible oa ob oc od ha hd x y input ok
  · exact mixed_23 oa ob oc od ha hd x y input ok
  · exact product_four_impossible oa ob oc od ha hd x y input ok
  · exact mixed_23 od oc ob oa hd ha (by rwa [mul_comm]) (by rwa [mul_comm]) rwgt rev
  · exact product_four_impossible od oc ob oa hd ha (by rwa [mul_comm]) (by rwa [mul_comm]) rwgt rev
  · exact double_three oa ob oc od ha hd x y input ok

end A261593Fourteen
#print axioms A261593Fourteen.heavy_endpoints_impossible
