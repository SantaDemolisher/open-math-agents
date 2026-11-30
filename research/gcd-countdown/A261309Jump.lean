import A261309Countdown

/-! An exact jump over a whole run of unit decrements in A261309. -/

namespace A261309Countdown

open OMA.S_oeis_a261309

/-- Largest input at most v divisible by a prime factor of D, or zero when none exists. -/
def pivot (D v : ℕ) : ℕ := D.primeFactors.sup fun p => v/p*p

theorem pivot_le (D v : ℕ) : pivot D v ≤ v :=
  Finset.sup_le fun p _ => Nat.div_mul_le_self v p

theorem coprime_above {D v x : ℕ} (hD : D≠0) (hl : pivot D v<x) (hu : x≤v) :
    x.Coprime D := by
  by_contra h
  obtain ⟨p,hp,⟨k,hk⟩,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hm := (Nat.mem_primeFactors.mpr ⟨hp,hd,hD⟩)
  have hk' : k*p≤v := by simpa [hk,Nat.mul_comm] using hu
  have hcap := (Nat.le_div_iff_mul_le hp.pos).mpr hk'
  have h₁ := Nat.mul_le_mul_right p hcap
  have h₂ : v/p*p ≤ pivot D v := Finset.le_sup (f:=fun p => v/p*p) hm
  rw [hk,Nat.mul_comm p k] at hl
  omega

theorem unit_block {n v w : ℕ} (hn : 0<n) (hv : a n=v) (hw : w≤v)
    (hc : ∀ x, w<x → x≤v → x.Coprime (9*(n+v)+8)) (j : ℕ) (hj : j≤v-w) :
    a (n+j)=v-j := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    have he := ih (by omega)
    have hpos : 0<a (n+j) := by omega
    have hline : 9*(n+v)+8=(9*(n+j)+8)+9*(v-j) := by omega
    have hcop := (hc (v-j) (by omega) (by omega)).gcd_eq_one
    rw [hline,Nat.gcd_add_mul_right_right] at hcop
    have hs := step (n:=n+j) (by omega) hpos
    rw [he,hcop] at hs
    rw [show n+j.succ=(n+j)+1 by omega,hs]
    omega

theorem jump {n v : ℕ} (hn : 0<n) (hv : a n=v) :
    let D := 9*(n+v)+8
    let w := pivot D v
    (∀ j≤v-w, a (n+j)=v-j) ∧
    (w=0 → a (n+v)=0) ∧ (0<w → a (n+(v-w)+1)=w-w.gcd D) := by
  intro D w
  have hD : D≠0 := by dsimp [D]; omega
  have hw : w≤v := pivot_le _ _
  have hc : ∀ x, w<x → x≤v → x.Coprime D := fun _ hl hu => coprime_above hD hl hu
  have H := unit_block hn hv hw hc
  refine ⟨H,?_,?_⟩
  · intro he
    exact (H v (by omega)).trans (Nat.sub_self v)
  · intro he
    have hval := H (v-w) (by omega)
    have hv' : a (n+(v-w))=w := by omega
    have hline : D=(9*(n+(v-w))+8)+9*w := by dsimp [D]; omega
    have hs := step (n:=n+(v-w)) (by omega) (by omega)
    rw [hv'] at hs
    rwa [hline,Nat.gcd_add_mul_right_right]

theorem infinitely_many_zeros : {n : ℕ | a n=0}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨k,_,hk⟩ := reaches_zero (n+1) (by omega)
  exact ⟨n+1+k,hk,by omega⟩

end A261309Countdown

#print axioms A261309Countdown.jump
#print axioms A261309Countdown.infinitely_many_zeros
