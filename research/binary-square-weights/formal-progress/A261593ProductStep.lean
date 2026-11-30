import A261593ProductSeed

/-! Refinement of two binary prefixes under the equation ab = 1+2^r. -/

namespace A261593Product

open A261593Weight OMA.S_oeis_a261593

def bitLen (n : ℕ) : ℕ := (Nat.digits 2 n).length

private theorem extension_mod (x q u : ℕ) : x+q*u ≡ x [MOD q] := by
  change (x+q*u)%q=x%q
  simp [Nat.add_mod]

private theorem pure_mod {r j : ℕ} (h : j ≤ r) : (1+2^r : ℕ) ≡ 1 [MOD 2^j] := by
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow (2:ℕ) h)).add_left 1

private theorem refinement_mod {a b x y u v q r j : ℕ} (eq : a*b=1+2^r)
    (ea : a=x+q*u) (eb : b=y+q*v) (eq' : q=2^j) (jr : j ≤ r) :
    x*y ≡ 1 [MOD q] := by
  have H := (extension_mod x q u).mul (extension_mod y q v)
  rw [←ea,←eb,eq] at H
  exact H.symm.trans (eq' ▸ pure_mod jr)

/-- The next occupied input position is below the bit length of the current
prefix product. Its possible parity pair and both remaining suffixes are explicit. -/
theorem next_bit {a b x y p U V r : ℕ} (eq : a*b=1+2^r) (px : 1 < x) (py : 1 < y)
    (ea : a=x+2^p*U) (eb : b=y+2^p*V) (more : 0 < U+V) :
    ∃ j e f u v : ℕ, p ≤ j ∧ j < bitLen (x*y) ∧ e ≤ 1 ∧ f ≤ 1 ∧ 0 < e+f ∧
      a=(x+2^j*e)+2^(j+1)*u ∧ b=(y+2^j*f)+2^(j+1)*v ∧
      (x+2^j*e)*(y+2^j*f) % 2^(j+1)=1 := by
  obtain ⟨t,u,v,eu,ev,od⟩ := peel_two U V more
  let j := p+t
  have jp : p ≤ j := by dsimp [j]; omega
  have A : a=x+2^j*u := by rw [ea,eu]; dsimp [j]; rw [pow_add,mul_assoc]
  have B : b=y+2^j*v := by rw [eb,ev]; dsimp [j]; rw [pow_add,mul_assoc]
  have oa : 1 ≤ a := by omega
  have ob : 1 ≤ b := by omega
  have ab1 : a ≤ a*b := by simpa only [mul_one] using Nat.mul_le_mul_left a ob
  have ab2 : b ≤ a*b := by simpa only [one_mul] using Nat.mul_le_mul_right b oa
  have bigger : 2^j < 2^r := by
    rcases od with h|h
    · have H := Nat.odd_iff.mp h
      have Q := Nat.mul_le_mul_left (2^j) (show 1 ≤ u by omega)
      rw [mul_one] at Q
      omega
    · have H := Nat.odd_iff.mp h
      have Q := Nat.mul_le_mul_left (2^j) (show 1 ≤ v by omega)
      rw [mul_one] at Q
      omega
  have jr : j < r := by
    by_contra! h
    have H := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have MM := refinement_mod eq A B rfl (Nat.le_of_lt jr)
  have len : x*y < 2^bitLen (x*y) := (Nat.digits_length_le_iff (by decide : 1<2) (x*y)).mp le_rfl
  have bound : j < bitLen (x*y) := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hxy : 1 < x*y := by nlinarith
    change x*y % 2^j=1 % 2^j at MM
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at MM
    omega
  let e := u%2
  let f := v%2
  have A' : a=(x+2^j*e)+2^(j+1)*(u/2) := A.trans (subtract_bits x j u)
  have B' : b=(y+2^j*f)+2^(j+1)*(v/2) := B.trans (subtract_bits y j v)
  refine ⟨j,e,f,u/2,v/2,jp,bound,by dsimp [e]; omega,by dsimp [f]; omega,?_,A',B',?_⟩
  · dsimp [e,f]
    rcases od with h|h <;> have := Nat.odd_iff.mp h <;> omega
  · have H := refinement_mod eq A' B' rfl (show j+1 ≤ r by omega)
    change (x+2^j*e)*(y+2^j*f) % 2^(j+1)=1 % 2^(j+1) at H
    rwa [Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega : j+1≠0) (by decide : 1 < 2))] at H

end A261593Product

#print axioms A261593Product.next_bit
