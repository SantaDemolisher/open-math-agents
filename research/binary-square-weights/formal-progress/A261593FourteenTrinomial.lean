import A261593TrinomialResidues
import A261593AlternatingQuotient
import A261593InverseObstructions

/-! The eight-bit quotient case of the residual trinomial forces h at most seven. -/

namespace A261593FourteenTrinomial
open A261593Residual

open OMA.S_oeis_a261593 A261593Weight

private theorem pow_zero_mod {r s : ℕ} (h : r ≤ s) :
    (2:ℕ)^s ≡ 0 [MOD 2^r] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ h)

private theorem quotient_low_weight {a b q L : ℕ} (ho : Odd a) (hq : q < 2^L)
    (he : a*b ≡ a*q [MOD 2^L]) : s2 q ≤ s2 b := by
  have H := Nat.ModEq.cancel_left_of_coprime (ho.coprime_two_left.pow_left L) he
  change b%2^L=q%2^L at H
  rw [Nat.mod_eq_of_lt hq] at H
  rw [←H]
  exact weight_low_bits b L

private theorem shifted_mersenne (h d : ℕ) (hd : 0 < d) :
    s2 (1+2^d*(2^h-1))=1+h := by
  rw [separated_weight (Nat.one_lt_pow (Nat.ne_of_gt hd) (by decide : 1 < 2)),mersenne_weight]
  rfl

private theorem bin_weight {h : ℕ} (hh : 0 < h) : s2 (1+2^h)=2 := by
  have H := separated_weight (y:=1) (Nat.one_lt_pow (Nat.ne_of_gt hh) (by decide : 1 < 2))
  simpa only [mul_one,show s2 1=1 by decide] using H

private theorem algebra_one (z : ℕ) (hz : 1 < z) :
    (z+1)*(1+z*(z-1))=1+z^3 ∧ 1+z*(z-1) < z^2 := by
  obtain ⟨w,hw⟩ : ∃ w,z=w+2 := ⟨z-2,by omega⟩
  rw [hw,show w+2-1=w+1 by omega]
  constructor <;> nlinarith

private theorem algebra_two (z : ℕ) (hz : 0 < z) :
    (2*z+1)*(1+z*(2*z-1))=1+z+z*(2*z)^2 := by
  obtain ⟨w,hw⟩ : ∃ w,z=w+1 := ⟨z-1,by omega⟩
  rw [hw,show 2*(w+1)-1=2*w+1 by omega]
  ring

private theorem algebra_three (z : ℕ) (hz : 1 < z) :
    (z+1)*(1+z+z^2*(z-1))=1+2*z+z^4 ∧ 1+z < z^2 := by
  obtain ⟨w,hw⟩ : ∃ w,z=w+2 := ⟨z-2,by omega⟩
  rw [hw,show w+2-1=w+1 by omega]
  constructor <;> nlinarith

private theorem prefix_bound {a b c q r s : ℕ} (ha : 2 ≤ a) (ho : Odd a) (hc : c < 2^r)
    (hrs : r ≤ s) (he : a*b=c+2^s) (hq : a*q=c+2^r) : s2 q ≤ s2 b := by
  have pos : q < 2^r := by
    have H := Nat.mul_le_mul_right q ha
    omega
  have h1 := (pow_zero_mod hrs).add_left c
  have h2 := (pow_zero_mod (s:=r) (by omega : r ≤ r)).add_left c
  apply quotient_low_weight ho pos
  rw [he,hq]
  exact h1.trans h2.symm

theorem binomial_exponent_bounded {h u v b : ℕ} (hh : 2 ≤ h) (hu : 0 < u) (huv : u < v)
    (he : (2^h+1)*b=1+2^u+2^v) (hb : 2 < s2 b) : h < s2 b := by
  by_contra! large
  let z := (2:ℕ)^h
  have hz : 1 < z := Nat.one_lt_pow (by omega) (by decide)
  have de : h=(h-1)+1 := by omega
  have zz : z=2*2^(h-1) := by change 2^h=_; conv_lhs => rw [de,pow_succ']
  have odd : Odd (z+1) := ⟨2^(h-1),by omega⟩
  have A2 : 2 ≤ z+1 := by omega
  change (z+1)*b=1+2^u+2^v at he
  have D : 2^h+1∣1+2^u+2^v := ⟨b,he.symm⟩
  have classes := trinomial_residue_classes hh D
  have uSmall : u < 2*h := by
    by_contra! hu2
    let q := 1+z*(z-1)
    have I := algebra_one z hz
    have eq3 : (2:ℕ)^(3*h)=z^3 := by rw [mul_comm,pow_mul]
    have eq2 : (2:ℕ)^(2*h)=z^2 := by rw [mul_comm,pow_mul]
    have cm : (z+1)*b ≡ 1 [MOD 2^(2*h)] := by
      rw [he]
      simpa using (((pow_zero_mod hu2).add_left 1).add (pow_zero_mod (show 2*h ≤ v by omega)))
    have cq : (z+1)*q ≡ 1 [MOD 2^(2*h)] := by
      rw [show (z+1)*q=1+2^(3*h) from I.1.trans (by rw [eq3])]
      simpa using (pow_zero_mod (show 2*h ≤ 3*h by omega)).add_left 1
    have L := quotient_low_weight odd (show q < 2^(2*h) by rw [eq2]; exact I.2) (cm.trans cq.symm)
    have W : s2 q=1+h := shifted_mersenne h h (by omega)
    omega
  rw [Nat.mod_eq_of_lt uSmall] at classes
  rcases classes with ⟨ua,va⟩|⟨ua,_⟩|⟨ua,va⟩
  · let r := (h-1)+2*h
    let q := 1+2^(h-1)*(z-1)
    have rle : r ≤ v := by
      have H := Nat.mod_add_div v (2*h)
      rw [va] at H
      by_cases E : v/(2*h)=0
      · rw [E,mul_zero] at H; omega
      · have Q := Nat.mul_le_mul_left (2*h) (Nat.pos_of_ne_zero E)
        dsimp [r]; omega
    have eqr : (2:ℕ)^r=2^(h-1)*z^2 := by
      dsimp [r,z]
      rw [pow_add,show 2*h=h*2 by ring,pow_mul]
    have Q : (z+1)*q=1+2^(h-1)+2^r := by
      rw [eqr]
      dsimp [q]
      rw [zz]
      exact algebra_two _ (by positivity)
    have cc : 1+2^(h-1) < 2^r := by
      have R := Nat.pow_le_pow_right (by decide : 0 < 2) (show h ≤ r by dsimp [r]; omega)
      change z ≤ 2^r at R
      have p := Nat.one_lt_pow (show h-1≠0 by omega) (by decide : 1 < 2)
      omega
    rw [ua] at he
    have L := prefix_bound A2 odd cc rle he Q
    have W : s2 q=1+h := shifted_mersenne h (h-1) (by omega)
    omega
  · omega
  · have v2 : v=2*h ∨ 4*h ≤ v := by
      have E := Nat.mod_add_div v (2*h)
      rw [va,zero_add] at E
      by_cases p : v/(2*h) ≤ 1
      · interval_cases t : v/(2*h) <;> simp [t] at E <;> omega
      · have Q := Nat.mul_le_mul_left (2*h) (show 2 ≤ v/(2*h) by omega)
        omega
    rw [ua] at he
    have eu : (2:ℕ)^(h+1)=2*z := by rw [pow_succ']
    have e2 : (2:ℕ)^(2*h)=z^2 := by rw [mul_comm,pow_mul]
    rcases v2 with small|high
    · have B : b=1+z := by
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < z+1)
        rw [he,small,eu,e2]; ring
      have K : s2 (1+z)=2 := bin_weight (by omega : 0 < h)
      rw [B] at hb
      omega
    · let q := 1+z+z^2*(z-1)
      have e4 : (2:ℕ)^(4*h)=z^4 := by rw [mul_comm,pow_mul]
      have I := algebra_three z hz
      have Q : (z+1)*q=1+2^(h+1)+2^(4*h) := by rw [eu,e4]; exact I.1
      have cc : 1+2^(h+1) < 2^(4*h) := by
        have R := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+2 ≤ 4*h by omega)
        rw [show h+2=(h+1)+1 by omega,pow_succ (2:ℕ) (h+1)] at R
        have P : 1 < (2:ℕ)^(h+1) := Nat.one_lt_pow (by omega) (by decide)
        omega
      have L := prefix_bound A2 odd cc high he Q
      have W : s2 q=2+h := by
        change s2 ((1+z)+z^2*(z-1))=2+h
        rw [←e2,separated_weight (show 1+z < 2^(2*h) by rw [e2]; exact I.2),
          show s2 (1+z)=2 from bin_weight (by omega : 0 < h)]
        exact congrArg (2+·) (mersenne_weight h)
      omega

end A261593FourteenTrinomial

#print axioms A261593FourteenTrinomial.binomial_exponent_bounded
