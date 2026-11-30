import A261593FourteenMixedProducts

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

private def discriminant (c p t : ℕ) := c^4+4*2^t-4*c*2^p

private theorem quadratic_roots {a b c p t : ℕ} (N : a+b*c=2^p) (M : b^2+a*c=2^t) :
    let s := Nat.sqrt (discriminant c p t)
    b=(c^2+s)/2 ∨ b=(c^2-s)/2 := by
  dsimp only
  by_cases hi : c^2 ≤ 2*b
  · let z := 2*b-c^2
    have e : 2*b=c^2+z := by dsimp [z]; omega
    have G : z^2+4*b*c^2=c^4+4*b^2 := by
      rw [show 4*b*c^2=2*(2*b)*c^2 by ring,show 4*b^2=(2*b)^2 by ring,e]
      ring
    have d : z^2+4*c*2^p=c^4+4*2^t := by rw [←N,←M]; nlinarith only [G]
    have eq : discriminant c p t=z^2 := by unfold discriminant; omega
    rw [eq,Nat.sqrt_eq']
    left
    omega
  · let z := c^2-2*b
    have e : c^2=2*b+z := by dsimp [z]; omega
    have G : z^2+4*b*c^2=c^4+4*b^2 := by rw [show c^4=(c^2)^2 by ring,e]; ring
    have d : z^2+4*c*2^p=c^4+4*2^t := by rw [←N,←M]; nlinarith only [G]
    have eq : discriminant c p t=z^2 := by unfold discriminant; omega
    rw [eq,Nat.sqrt_eq']
    right
    omega

private def rejected (a b k : ℕ) : Bool :=
  decide (a ≤ 1 ∨ b ≤ 1 ∨ s2 a+s2 b+k+1≠14 ∨ s2 (a^2)+s2 (a*b)+k≠9)

private def testMN (k c p t b : ℕ) : Bool :=
  let a := 2^p-b*c
  decide (a+b*c≠2^p ∨ b^2+a*c≠2^t) || rejected a b k

private def mnRow (k c : ℕ) : Bool :=
  (List.range 21).all fun p => (List.range 104).all fun t =>
    let q := Nat.sqrt (discriminant c p t)
    testMN k c p t ((c^2+q)/2) && testMN k c p t ((c^2-q)/2)

private def rRow (k c : ℕ) : Bool :=
  (List.range 14).all fun r =>
    let b := 2^r-c^2
    decide (c^2+b≠2^r ∨ b ≤ 1 ∨ s2 b+k+2>14) ||
      ((List.range 21).all (fun p =>
        let a := 2^p-b*c
        decide (a+b*c≠2^p) || rejected a b k) &&
       (List.range 104).all (fun t =>
        let a := (2^t-b^2)/c
        decide (b^2+a*c≠2^t) || rejected a b k))

private def twoTests (k c : ℕ) := mnRow k c && rRow k c

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1800000 in
private theorem checkOne : twoTests 1 1=true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1800000 in
private theorem checkTwo (s : Fin 21) : twoTests 2 (1+2^(s:ℕ))=true := by
  fin_cases s <;> decide +kernel

private theorem reject_iff {a b k : ℕ} (ha : 1 < a) (hb : 1 < b) (w : s2 a+s2 b+k+1=14)
    (outer : s2 (a^2)+s2 (a*b)+k=9) : rejected a b k≠true := by
  intro h
  have H := of_decide_eq_true h
  omega

theorem two_simple_end {A B C : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C)
    (input : s2 A+s2 B+s2 C+1=14) (ok : compatible A B C 1)
    (smallC : s2 C ≤ 2) (outer : s2 (A^2)+s2 (A*B)+s2 C=9) : False := by
  obtain ⟨wa,wb,_,_⟩ := one_endpoint oa ob oc input ok
  have pa : 0 < A := by have := Nat.odd_iff.mp oa; omega
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have ha : 1 < A := by by_contra! h; interval_cases A <;> contradiction
  have hb : 1 < B := by by_contra! h; interval_cases B <;> contradiction
  have wc := weight_pos_of_pos pc
  have contradicts := reject_iff ha hb input outer
  obtain ⟨u,v,z,_,budget⟩ := ok
  unfold outerWeight mixedWeight at budget
  simp only [mul_one,one_pow,show s2 1=1 by decide] at budget
  have M := oddFloor_le (ob.pow (n:=2)) (oa.mul oc) u
  have N := oddFloor_le oa (ob.mul oc) v
  have R := oddFloor_le (oc.pow (n:=2)) ob z
  have pair : (s2 (B^2+A*C)=1 ∧ s2 (A+B*C)=1) ∨
      (s2 (C^2+B)=1 ∧ (s2 (A+B*C)=1 ∨ s2 (B^2+A*C)=1)) := by
    unfold oddFloor at M N R
    split at M <;> split at N <;> split at R <;> omega
  have capM {t : ℕ} (e : B^2+A*C=2^t) : t < 104 := by
    have Z := complement_weight_equation (show 0 < B^2 by positivity) (show A*C+B^2=2^t by omega)
    have P := weight_pred_of_odd (ob.pow (n:=2))
    have Q := weight_mul_le B B
    rw [←pow_two] at Q
    have S := weight_mul_le A C
    have h1 : s2 A*s2 C ≤ 2*s2 A := by nlinarith [Nat.mul_le_mul_left (s2 A) smallC]
    have h2 : s2 B*s2 B ≤ 10*s2 B := by
      have b : s2 B ≤ 10 := by omega
      nlinarith [Nat.mul_le_mul_left (s2 B) b]
    omega
  have capN {p : ℕ} (e : A+B*C=2^p) : p < 21 := by
    have Z := complement_weight_equation pa (show B*C+A=2^p by omega)
    have P := weight_pred_of_odd oa
    have S := weight_mul_le B C
    rcases (show s2 C=1 ∨ s2 C=2 by omega) with w|w <;> rw [w] at S <;> omega
  have capR {r : ℕ} (e : C^2+B=2^r) : r < 14 := by
    have Z := complement_weight_equation pb e
    have P := weight_pred_of_odd ob
    have S := weight_mul_le C C
    rw [←pow_two] at S
    rcases (show s2 C=1 ∨ s2 C=2 by omega) with w|w <;> rw [w] at S <;> omega
  have boundC : C < 2^21 := by
    rcases pair with ⟨_,n⟩|⟨r,_⟩
    · obtain ⟨p,ep⟩ := (weight_one_iff _).mp n
      have z := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show p ≤ 21 by have := capN ep; omega)
      have w := Nat.le_mul_of_pos_left C pb
      omega
    · obtain ⟨r,er⟩ := (weight_one_iff _).mp r
      have z := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show r ≤ 21 by have := capR er; omega)
      nlinarith
  have checked : twoTests (s2 C) C=true := by
    rcases (show s2 C=1 ∨ s2 C=2 by omega) with w|w
    · obtain rfl := (odd_weight_one_iff oc).mp w
      exact checkOne
    · obtain ⟨s,es⟩ := odd_weight_two_form oc w
      have cap : s < 21 := by
        by_contra! big
        have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) big
        omega
      rw [w,es]
      exact checkTwo ⟨s,cap⟩
  unfold twoTests at checked
  rw [Bool.and_eq_true] at checked
  obtain ⟨mn,rr⟩ := checked
  rcases pair with ⟨m,n⟩|⟨r,other⟩
  · obtain ⟨t,et⟩ := (weight_one_iff _).mp m
    obtain ⟨p,ep⟩ := (weight_one_iff _).mp n
    have tab := List.all_eq_true.mp (List.all_eq_true.mp mn p (List.mem_range.mpr (capN ep)))
      t (List.mem_range.mpr (capM et))
    have check : testMN (s2 C) C p t B=true := by
      dsimp only at tab
      rw [Bool.and_eq_true] at tab
      obtain ⟨x,y⟩ := tab
      rcases quadratic_roots ep et with h|h
      · simpa only [←h] using x
      · simpa only [←h] using y
    unfold testMN at check
    rw [show 2^p-B*C=A by omega,Bool.or_eq_true,decide_eq_true_eq] at check
    exact contradicts (check.resolve_left (by simp [ep,et]))
  · obtain ⟨r,er⟩ := (weight_one_iff _).mp r
    have tab := List.all_eq_true.mp rr r (List.mem_range.mpr (capR er))
    change (decide (C^2+(2^r-C^2)≠2^r ∨ 2^r-C^2 ≤ 1 ∨ s2 (2^r-C^2)+s2 C+2>14) || _)=true at tab
    rw [show 2^r-C^2=B by omega,Bool.or_eq_true,decide_eq_true_eq] at tab
    have both := tab.resolve_left (by omega)
    rw [Bool.and_eq_true] at both
    obtain ⟨nr,mr⟩ := both
    rcases other with n|m
    · obtain ⟨p,ep⟩ := (weight_one_iff _).mp n
      have chk := List.all_eq_true.mp nr p (List.mem_range.mpr (capN ep))
      change (decide ((2^p-B*C)+B*C≠2^p) || rejected (2^p-B*C) B (s2 C))=true at chk
      rw [show 2^p-B*C=A by omega,Bool.or_eq_true,decide_eq_true_eq] at chk
      exact contradicts (chk.resolve_left (not_not.mpr ep))
    · obtain ⟨t,et⟩ := (weight_one_iff _).mp m
      have chk := List.all_eq_true.mp mr t (List.mem_range.mpr (capM et))
      have adiv : (2^t-B^2)/C=A := by rw [←et,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ pc]
      change (decide (B^2+((2^t-B^2)/C)*C≠2^t) || rejected ((2^t-B^2)/C) B (s2 C))=true at chk
      rw [adiv,Bool.or_eq_true,decide_eq_true_eq] at chk
      exact contradicts (chk.resolve_left (not_not.mpr et))

end A261593Fourteen
#print axioms A261593Fourteen.two_simple_end
