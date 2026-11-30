import A261593ThreeAPHeavyEnds
import A261593WeightBounds

/-! Universal seed bound for a product of two odd nonunits with two binary ones. -/

namespace A261593Product

open A261593Weight OMA.S_oeis_a261593

theorem peel_two (u v : ℕ) (hp : 0 < u+v) :
    ∃ t U V : ℕ, u=2^t*U ∧ v=2^t*V ∧ (Odd U ∨ Odd V) := by
  by_cases zu : u=0
  · subst u
    obtain ⟨t,V,ov,ev⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : v≠0)
    exact ⟨t,0,V,by simp,ev,Or.inr ov⟩
  by_cases zv : v=0
  · subst v
    obtain ⟨t,U,ou,eu⟩ := Nat.exists_eq_two_pow_mul_odd zu
    exact ⟨t,U,0,eu,by simp,Or.inl ou⟩
  obtain ⟨i,U,ou,eu⟩ := Nat.exists_eq_two_pow_mul_odd zu
  obtain ⟨j,V,ov,ev⟩ := Nat.exists_eq_two_pow_mul_odd zv
  by_cases ij : i ≤ j
  · exact ⟨i,U,2^(j-i)*V,eu,by rw [ev,←mul_assoc,←pow_add,show i+(j-i)=j by omega],Or.inl ou⟩
  · exact ⟨j,2^(i-j)*U,V,by rw [eu,←mul_assoc,←pow_add,show j+(i-j)=i by omega],ev,Or.inr ov⟩

theorem subtract_bits (x j U : ℕ) :
    x+2^j*U=(x+2^j*(U%2))+2^(j+1)*(U/2) := by
  have E := congrArg (fun q : ℕ => 2^j*q) (Nat.mod_add_div U 2)
  rw [pow_succ]
  nlinarith only [E]

private theorem residue_weight {U s : ℕ} (os : Odd U) (hs : 0 < s) :
    Odd (U%2^s) := by
  have dvd : (2:ℕ)∣2^s := by
    simpa only [pow_one] using pow_dvd_pow 2 (by omega : 1 ≤ s)
  exact Nat.odd_iff.mpr (by rw [Nat.mod_mod_of_dvd _ dvd]; exact Nat.odd_iff.mp os)

/-- Both factors have the same first positive bit, at s, and s+3 is at most
their total weight. Higher input bits are wholly contained in the suffixes. -/
theorem bounded_seed {a b r : ℕ} (oa : Odd a) (ob : Odd b) (na : 1 < a) (nb : 1 < b)
    (eq : a*b=1+2^r) :
    ∃ s A B : ℕ, 0 < s ∧ s+3 ≤ s2 a+s2 b ∧
      a=(1+2^s)+2^(s+1)*A ∧ b=(1+2^s)+2^(s+1)*B := by
  obtain ⟨u,eu⟩ := oa
  obtain ⟨v,ev⟩ := ob
  obtain ⟨t,U,V,hu,hv,od⟩ := peel_two u v (by omega)
  let s := t+1
  have hs : 0 < s := by dsimp [s]; omega
  have ea : a=1+2^s*U := by rw [eu,hu]; dsimp [s]; rw [pow_succ]; ring
  have eb : b=1+2^s*V := by rw [ev,hv]; dsimp [s]; rw [pow_succ]; ring
  have pu : 0 < U := by
    by_contra! h
    rw [show U=0 by omega,mul_zero,add_zero] at ea
    omega
  have pv : 0 < V := by
    by_contra! h
    rw [show V=0 by omega,mul_zero,add_zero] at eb
    omega
  have pw : 1 < (2:ℕ)^s := Nat.one_lt_pow (by omega) (by decide)
  have mul : 2^s*(U+V+2^s*(U*V))=2^r := by
    rw [ea,eb] at eq
    nlinarith only [eq]
  have R : s+s < r := by
    by_contra! h
    have H := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_add] at H
    have pUV : 1 ≤ U*V := Nat.mul_pos pu pv
    have K := Nat.mul_le_mul_left (2^s*2^s) pUV
    simp only [mul_one] at K
    have pU := Nat.mul_pos (by omega : 0 < (2:ℕ)^s) pu
    nlinarith only [H,K,mul,pU,Nat.zero_le (2^s*V)]
  obtain ⟨d,hd⟩ : ∃ d, r=s+(s+d) := ⟨r-(s+s),by omega⟩
  rw [hd,pow_add (2:ℕ) s (s+d)] at mul
  have cm := mul_left_cancel₀ (by positivity : (2:ℕ)^s≠0) mul
  rw [pow_add (2:ℕ) s d] at cm
  have dv : (2:ℕ)^s∣U+V := by
    have D : 2^s ∣ U+V+2^s*(U*V) := ⟨2^d,cm⟩
    exact (Nat.dvd_add_iff_left (dvd_mul_right (2^s) (U*V))).mpr D
  have lo := Nat.modEq_zero_iff_dvd.mpr dv
  change (U+V)%2^s=0%2^s at lo
  rw [Nat.add_mod,Nat.zero_mod] at lo
  have lu := Nat.mod_lt U (by positivity : 0 < (2:ℕ)^s)
  have lv := Nat.mod_lt V (by positivity : 0 < (2:ℕ)^s)
  have du : (2:ℕ)∣2^s := by
    simpa only [pow_one] using pow_dvd_pow 2 (show 1 ≤ s by omega)
  have evenUV := dvd_trans du dv
  have modUV := Nat.mod_eq_zero_of_dvd evenUV
  have ou : Odd U := by
    rcases od with h|h
    · exact h
    · exact Nat.odd_iff.mpr (by have := Nat.odd_iff.mp h; omega)
  have ov : Odd V := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ou; omega)
  have ou' := residue_weight ou hs
  have ov' := residue_weight ov hs
  have posu := Nat.odd_iff.mp ou'
  have posv := Nat.odd_iff.mp ov'
  have sum : U%2^s+V%2^s=2^s := by
    by_cases h : U%2^s+V%2^s < 2^s
    · rw [Nat.mod_eq_of_lt h] at lo; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at lo; omega
  have C := complement_weight_equation (by omega : 0 < V%2^s) sum
  have D := weight_pred_of_odd ov'
  have X := weight_low_bits U s
  have Y := weight_low_bits V s
  have wa := separated_weight (y:=U) pw
  have wb := separated_weight (y:=V) pw
  rw [←ea] at wa
  rw [←eb] at wb
  have w1 : s2 1=1 := by decide
  refine ⟨s,U/2,V/2,hs,by omega,?_,?_⟩
  · rw [ea,subtract_bits 1 s U,Nat.odd_iff.mp ou,mul_one]
  · rw [eb,subtract_bits 1 s V,Nat.odd_iff.mp ov,mul_one]

end A261593Product

#print axioms A261593Product.bounded_seed
