import A261593ThreeAPHeavyEnds
import A261593WeightBounds

/-! A three-bit odd square with a nonbinomial root has its first positive
root bit bounded explicitly by the weight of the root itself. -/

namespace A261593SparseSquare

open A261593Weight OMA.S_oeis_a261593

private theorem odd_shift {t c d : ℕ} (ht : 0 < t) (hc : Odd c) : Odd (c+2^t*d) := by
  obtain ⟨s,hs⟩ := hc
  obtain ⟨i,hi⟩ : ∃ i,t=i+1 := ⟨t-1,by omega⟩
  exact ⟨s+2^i*d,by rw [hi,hs,pow_succ]; ring⟩

/-- At root 1+2^(t+1)c with c an odd nonunit and t>0, the next t-bit
block forced by a three-bit square consists entirely of ones. -/
theorem sparse_seed_bound {t c : ℕ} (ht : 0 < t) (oc : Odd c) (nc : 1 < c)
    (hsq : s2 ((1+2^(t+1)*c)^2)=3) : t+2 ≤ s2 (1+2^(t+1)*c) := by
  let z := (2:ℕ)^t
  have pz : 1 < z := Nat.one_lt_pow (by omega) (by decide)
  have Q : (1+2^(t+1)*c)^2=1+2^(t+2)*(c+z*c^2) := by
    dsimp only [z]
    rw [show t+2=(t+1)+1 by omega,pow_succ (2:ℕ) (t+1),pow_succ (2:ℕ) t]
    ring
  rw [Q,separated_weight (Nat.one_lt_pow (by omega : t+2≠0) (by decide : 1<2))] at hsq
  have w1 : s2 1=1 := by decide
  obtain ⟨e,H⟩ := odd_weight_two_form (odd_shift (d:=c^2) ht oc) (by change s2 (c+z*c^2)=2; omega)
  change c+z*c^2=1+2^e at H
  have square : 1 ≤ c^2 := by nlinarith
  have le := Nat.mul_le_mul_left z square
  rw [mul_one] at le
  have te : t ≤ e := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt h)
    change 2^e ≤ z at hp
    omega
  have D : z∣2^e := pow_dvd_pow 2 te
  have cd : z∣c-1 := by
    have E : c-1+z*c^2=2^e := by omega
    rw [←E] at D
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr D
  obtain ⟨d,ed⟩ := cd
  have ec : c=1+z*d := by omega
  have pd : 0 < d := by
    by_contra! h
    rw [show d=0 by omega,mul_zero,add_zero] at ec
    omega
  have ez : (2:ℕ)^e=z*2^(e-t) := by
    dsimp only [z]
    rw [←pow_add,show t+(e-t)=e by omega]
  have hc' : z*(d+c^2)=z*2^(e-t) := by rw [←ez,mul_add,←ed]; omega
  have hc := mul_left_cancel₀ (by omega : z≠0) hc'
  have zl : z ≤ c := by
    have P := Nat.mul_le_mul_left z (show 1 ≤ d by omega)
    rw [mul_one] at P
    omega
  have cs : c ≤ c^2 := by nlinarith
  have tt : t ≤ e-t := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt h)
    change 2^(e-t) ≤ z at hp
    omega
  have dv : z∣d+c^2 := hc ▸ pow_dvd_pow 2 tt
  have cm : c ≡ 1 [MOD z] := by rw [ec]; simp [Nat.ModEq,Nat.add_mod]
  have rem := (cm.pow 2).add_left d
  simp only [one_pow] at rem
  have zero := rem.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)
  change (d+1)%z=0%z at zero
  rw [Nat.add_mod,Nat.mod_eq_of_lt pz,Nat.zero_mod] at zero
  have rd := Nat.mod_lt d (by omega : 0 < z)
  have e' : d%z=z-1 := by
    by_contra! hn
    rw [Nat.mod_eq_of_lt (by omega)] at zero
    omega
  have wd := weight_low_bits d t
  change s2 (d%z) ≤ s2 d at wd
  rw [e',show s2 (z-1)=t from mersenne_weight t] at wd
  have wc : s2 c=1+s2 d := by rw [ec,separated_weight pz,w1]
  rw [separated_weight (Nat.one_lt_pow (by omega : t+1≠0) (by decide : 1<2)),w1,wc]
  omega

end A261593SparseSquare

#print axioms A261593SparseSquare.sparse_seed_bound
