import OMAStatements.S_oeis_a261309

/-! Sharp bounds for the next zero of the A261309 gcd recurrence. -/

namespace A261309Countdown

open OMA.S_oeis_a261309

theorem reset {n : ℕ} (hn : 0<n) (hz : a n=0) : a (n+1)=9*n+8 := by
  rw [a, if_neg (by omega), hz, Nat.gcd_zero_left]
  exact (Int.natAbs_natCast_sub_natCast_of_le (show 0≤9*n+8 by omega)).trans (Nat.sub_zero _)

theorem step {n : ℕ} (hn : 0<n) (hv : 0<a n) :
    a (n+1)=a n-(a n).gcd (9*n+8) := by
  rw [a,if_neg (by omega)]
  exact Int.natAbs_natCast_sub_natCast_of_ge (Nat.gcd_le_left _ hv)

theorem decreases {n : ℕ} (hn : 0<n) (hv : 0<a n) : a (n+1)<a n := by
  rw [step hn hv]
  have := Nat.gcd_pos_of_pos_left (9*n+8) hv
  omega

theorem reaches_zero (n : ℕ) (hn : 0<n) : ∃ k ≤ a n, a (n+k)=0 := by
  generalize hv : a n=v
  induction v using Nat.strong_induction_on generalizing n with
  | h v ih =>
    by_cases h0 : v=0
    · exact ⟨0,by omega,by simpa [h0] using hv⟩
    · have ht : a (n+1)<v := hv ▸ decreases hn (by omega)
      obtain ⟨k,hk,hz⟩ := ih (a (n+1)) ht (n+1) (by omega) rfl
      exact ⟨k+1,by omega,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz⟩

private theorem before_zero_bound {n : ℕ} (hn : 0<n) (k : ℕ)
    (h : ∀ j<k, a (n+j)≠0) : a (n+k)+k ≤ a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb := ih (fun j hj => h j (by omega))
    have hp : 0<a (n+k) := Nat.pos_of_ne_zero (h k (by omega))
    have hd := decreases (show 0<n+k by omega) hp
    rw [show n+k.succ=(n+k)+1 by omega]
    omega

theorem no_early_zero_iff {n : ℕ} (hn : 0<n) :
    (∀ j<a n, a (n+j)≠0) ↔ ∀ j≤a n, a (n+j)=a n-j := by
  constructor
  · intro H j hj
    have hu := before_zero_bound hn j (fun u hu => H u (by omega))
    obtain ⟨k,hk,hz⟩ := reaches_zero (n+j) (by omega)
    have hl : a n≤j+k := by
      by_contra! he
      exact H (j+k) he (by simpa [Nat.add_assoc] using hz)
    omega
  · intro H j hj
    rw [H j hj.le]
    omega

private theorem gcd_on_line {n v i : ℕ} (hi : i≤v) :
    (v-i).gcd (9*(n+i)+8)=(v-i).gcd (9*(n+v)+8) := by
  have H : 9*(n+v)+8 = (9*(n+i)+8)+9*(v-i) := by omega
  rw [H,Nat.gcd_add_mul_right_right]

theorem countdown_iff {n : ℕ} (hn : 0<n) :
    (∀ j≤a n, a (n+j)=a n-j) ↔ a n < (9*(n+a n)+8).minFac := by
  let v := a n
  let D := 9*(n+v)+8
  change (∀ j≤v, a (n+j)=v-j) ↔ v<D.minFac
  constructor
  · intro H
    by_contra! hm
    let i := v-D.minFac
    have hD : D≠1 := by dsimp [D]; omega
    have h2 := (Nat.minFac_prime hD).two_le
    have hi : i+1≤v := by dsimp [i]; omega
    have he : v-i=D.minFac := by dsimp [i]; omega
    have hv := (H i (by omega)).trans he
    have hg := gcd_on_line (n:=n) (v:=v) (i:=i) (by omega)
    rw [he] at hg
    change D.minFac.gcd (9*(n+i)+8)=D.minFac.gcd D at hg
    rw [Nat.gcd_eq_left (Nat.minFac_dvd D)] at hg
    have hs := step (n:=n+i) (by omega) (show 0<a (n+i) by omega)
    rw [hv,hg,Nat.sub_self] at hs
    have hnext := H (i+1) hi
    rw [← Nat.add_assoc] at hnext
    dsimp [i] at hnext hs
    omega
  · intro H j hj
    induction j with
    | zero => simp [v]
    | succ j ih =>
      have hj' : j<v := by omega
      have he := ih hj'.le
      have hpos : 0<v-j := by omega
      have hg := gcd_on_line (n:=n) (v:=v) (i:=j) hj'.le
      change (v-j).gcd (9*(n+j)+8)=(v-j).gcd D at hg
      have hc : (v-j).gcd D=1 :=
        (Nat.coprime_of_lt_minFac hpos.ne' (by omega : v-j<D.minFac)).symm.gcd_eq_one
      have hs := step (n:=n+j) (by omega) (show 0<a (n+j) by omega)
      rw [he,hg,hc] at hs
      rw [show n+j.succ=(n+j)+1 by omega,hs]
      omega

/-- Every zero has a successor by 10t+9. -/
theorem successor_bound {t : ℕ} (ht : 0<t) (hz : a t=0) :
    ∃ s : ℕ, t<s ∧ s≤10*t+9 ∧ a s=0 := by
  obtain ⟨k,hk,h⟩ := reaches_zero (t+1) (by omega)
  rw [reset ht hz] at hk
  exact ⟨t+1+k,by omega,by omega,h⟩

/-- The maximal possible gap is achieved exactly when its endpoint yields a prime. -/
theorem maximal_gap_iff {t : ℕ} (ht : 0<t) (hz : a t=0) :
    (a (10*t+9)=0 ∧ ∀ s : ℕ, t<s → s<10*t+9 → a s≠0) ↔ (90*t+89).Prime := by
  let n := t+1
  have hn : 0<n := by dsimp [n]; omega
  have hv : a n=9*t+8 := reset ht hz
  have hl : n+a n=10*t+9 := by rw [hv]; dsimp [n]; omega
  have hc : (∀ j<a n, a (n+j)≠0) ↔ a n < (90*t+89).minFac := by
    have hh := (no_early_zero_iff hn).trans (countdown_iff hn)
    rwa [hl,show 9*(10*t+9)+8=90*t+89 by omega] at hh
  have prm : a n < (90*t+89).minFac ↔ (90*t+89).Prime := by
    constructor
    · intro H
      by_contra h
      have hs := Nat.minFac_sq_le_self (by omega : 0<90*t+89) h
      have hs' := Nat.pow_le_pow_left (by omega : 9*t+9 ≤ (90*t+89).minFac) 2
      nlinarith only [hs,hs',ht]
    · intro h
      rw [h.minFac_eq,hv]
      omega
  rw [←prm,←hc]
  constructor
  · rintro ⟨_,H⟩ j hj
    exact H (n+j) (by dsimp [n]; omega) (by omega)
  · intro H
    have h := (no_early_zero_iff hn).mp H (a n) (by omega)
    rw [hl,Nat.sub_self] at h
    refine ⟨h,?_⟩
    intro s hlow hupp
    have hj : s-n<a n := by dsimp [n] at *; omega
    have he : n+(s-n)=s := by dsimp [n]; omega
    simpa only [he] using H (s-n) hj

end A261309Countdown

#print axioms A261309Countdown.countdown_iff
#print axioms A261309Countdown.successor_bound
#print axioms A261309Countdown.maximal_gap_iff
