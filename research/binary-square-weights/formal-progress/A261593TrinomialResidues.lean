import Mathlib

/-! The residues of two positive exponents in an odd trinomial multiple
of a binary binomial. Each reduction and divisibility implication is exact. -/

namespace A261593Residual

private def signedResidue (h j : ℕ) : ℤ :=
  let r := j%(2*h)
  if r<h then 2^r else -(2^(r-h))

private theorem power_signed_residue (h j : ℕ) :
    (2:ℤ)^j ≡ signedResidue h j [ZMOD (2:ℤ)^h+1] := by
  have base : (2:ℤ)^h ≡ -1 [ZMOD (2:ℤ)^h+1] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-1,by ring⟩
  have periodic : (2:ℤ)^(2*h) ≡ 1 [ZMOD (2:ℤ)^h+1] := by
    rw [two_mul h,pow_add]
    simpa using base.mul base
  let r := j%(2*h)
  let q := j/(2*h)
  have decomp : r+2*h*q=j := Nat.mod_add_div _ _
  have reduce : (2:ℤ)^j ≡ (2:ℤ)^r [ZMOD (2:ℤ)^h+1] := by
    calc
      (2:ℤ)^j = (2:ℤ)^r*((2:ℤ)^(2*h))^q := by rw [←decomp,pow_add,pow_mul]
      _ ≡ (2:ℤ)^r*1 [ZMOD (2:ℤ)^h+1] := by simpa only [one_pow] using (periodic.pow q).mul_left ((2:ℤ)^r)
      _ = (2:ℤ)^r := mul_one _
  apply reduce.trans
  change (2:ℤ)^r ≡ (if r<h then 2^r else -(2^(r-h))) [ZMOD (2:ℤ)^h+1]
  split_ifs with hr
  · rfl
  · have eq : (2:ℤ)^r=2^h*2^(r-h) := by rw [←pow_add,Nat.add_sub_of_le (by omega : h≤r)]
    rw [eq]
    simpa only [neg_one_mul] using base.mul_right ((2:ℤ)^(r-h))

private theorem narrow_multiple {M z : ℤ} (hM : 0 < M) (lo : -M<z) (hi : z≤M) (D : M∣z) :
    z=0 ∨ z=M := by
  obtain ⟨q,hq⟩ := D
  have l : 0≤q := by
    by_contra! hn
    have Q := mul_le_mul_of_nonneg_left (show q≤-1 by omega) hM.le
    rw [mul_neg_one] at Q
    omega
  have u : q≤1 := by
    by_contra! hn
    have Q := mul_le_mul_of_nonneg_left (show 2≤q by omega) hM.le
    omega
  rcases (show q=0 ∨ q=1 by omega) with h|h <;> simp [h] at hq <;> omega

private theorem half_bound {h r : ℕ} (hr : r<h) :
    0<(2:ℤ)^r ∧ (2:ℤ)^r≤(2:ℤ)^(h-1) ∧ (2:ℤ)^h=2*(2:ℤ)^(h-1) := by
  refine ⟨by positivity,?_,?_⟩
  · exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (show r≤h-1 by omega)
  · rw [←pow_succ' (2:ℤ) (h-1),Nat.sub_add_cancel (by omega : 1≤h)]

private theorem pow_inj {u v : ℕ} (e : (2:ℤ)^u=2^v) : u=v := by
  apply (Nat.pow_right_inj (by decide : 1<2)).mp
  exact_mod_cast e

private theorem powers_one_apart {u v : ℕ} (eq : (2:ℤ)^u+1=2^v) : u=0 ∧ v=1 := by
  cases u with
  | zero =>
    exact ⟨rfl,pow_inj (by norm_num at eq ⊢; omega)⟩
  | succ u =>
    cases v with
    | zero =>
      have p : 0 < (2:ℤ)^(u+1) := by positivity
      rw [pow_zero] at eq
      omega
    | succ v => rw [pow_succ (2:ℤ) u,pow_succ (2:ℤ) v] at eq; omega

private theorem both_plus {h r s : ℕ} (hr : r<h) (hs : s<h)
    (D : (2:ℤ)^h+1 ∣ 1+2^r+2^s) : r=h-1 ∧ s=h-1 := by
  obtain ⟨ra,rb,re⟩ := half_bound hr
  obtain ⟨sa,sb,_⟩ := half_bound hs
  have H := narrow_multiple (M:=(2:ℤ)^h+1) (z:=1+2^r+2^s) (by positivity) (by omega) (by omega) D
  exact ⟨pow_inj (by omega),pow_inj (by omega)⟩

private theorem mixed {h r s : ℕ} (hr : r<h) (hs : s<h)
    (D : (2:ℤ)^h+1 ∣ 1+2^r-2^s) : r=0 ∧ s=1 := by
  obtain ⟨ra,rb,re⟩ := half_bound hr
  obtain ⟨sa,sb,_⟩ := half_bound hs
  have H := narrow_multiple (M:=(2:ℤ)^h+1) (z:=1+2^r-2^s) (by positivity) (by omega) (by omega) D
  exact powers_one_apart (by omega)

private theorem both_minus {h r s : ℕ} (hr : r<h) (hs : s<h)
    (D : (2:ℤ)^h+1 ∣ 1-2^r-2^s) : False := by
  obtain ⟨ra,rb,re⟩ := half_bound hr
  obtain ⟨sa,sb,_⟩ := half_bound hs
  have H := narrow_multiple (M:=(2:ℤ)^h+1) (z:=1-2^r-2^s) (by positivity) (by omega) (by omega) D
  omega

theorem trinomial_residue_classes {h u v : ℕ} (hh : 2≤h)
    (D : (2:ℕ)^h+1 ∣ 1+2^u+2^v) :
    (u%(2*h)=h-1 ∧ v%(2*h)=h-1) ∨
    (u%(2*h)=0 ∧ v%(2*h)=h+1) ∨ (u%(2*h)=h+1 ∧ v%(2*h)=0) := by
  let r := u%(2*h)
  let s := v%(2*h)
  have hr : r<2*h := Nat.mod_lt _ (by omega)
  have hs : s<2*h := Nat.mod_lt _ (by omega)
  have DZ : (2:ℤ)^h+1 ∣ 1+2^u+2^v := by exact_mod_cast D
  have E := ((power_signed_residue h u).add_left 1).add (power_signed_residue h v)
  have B := Int.modEq_zero_iff_dvd.mp (E.symm.trans DZ.modEq_zero_int)
  change (2:ℤ)^h+1 ∣ 1+(if r<h then 2^r else -(2^(r-h)))+
    (if s<h then 2^s else -(2^(s-h))) at B
  change (r=h-1 ∧ s=h-1) ∨ (r=0 ∧ s=h+1) ∨ (r=h+1 ∧ s=0)
  by_cases R : r<h <;> by_cases S : s<h <;> simp only [R,S,if_true,if_false,←sub_eq_add_neg] at B
  · exact Or.inl (both_plus R S B)
  · have H := mixed R (show s-h<h by omega) B
    omega
  · have H := mixed S (show r-h<h by omega) (by convert B using 1 <;> ring)
    omega
  · exact (both_minus (show r-h<h by omega) (show s-h<h by omega) B).elim

end A261593Residual

#print axioms A261593Residual.trinomial_residue_classes
