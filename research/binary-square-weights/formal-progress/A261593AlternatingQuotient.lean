import A261593WeightTwoSquare
import A261593SeparatedBlocks

/-! Binary weights of odd factors B for which (2^h+1)B has two set bits. -/

namespace A261593Weight

open OMA.S_oeis_a261593

private theorem two_sq_identity (h : ℕ) :
    ((2:ℕ)^h+1)*(2^h-1)+1=2^(2*h) := by
  have hp : 0<(2:ℕ)^h := by positivity
  have H : (2^h-1)+1=(2:ℕ)^h := by omega
  rw [two_mul,pow_add]
  nlinarith only [congrArg (fun x : ℕ => 2^h*x) H,H]

private theorem reduce_binomial_dvd (h s : ℕ) :
    2^h+1 ∣ 1+2^(s+2*h) ↔ 2^h+1 ∣ 1+2^s := by
  have E : 1+2^(s+2*h)=(1+2^s)+(2^h+1)*(2^s*(2^h-1)) := by
    rw [pow_add,←two_sq_identity h]
    ring
  rw [E]
  exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).symm

theorem binomial_dvd_exponent {h r : ℕ} (hh : 0<h) (D : 2^h+1 ∣ 1+2^r) :
    ∃ j : ℕ, r=(2*j+1)*h := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : 2*h≤r
    · let s := r-2*h
      have he : r=s+2*h := by dsimp [s]; omega
      obtain ⟨j,hj⟩ := ih s (by dsimp [s]; omega) ((reduce_binomial_dvd h s).mp (he ▸ D))
      refine ⟨j+1,?_⟩
      rw [he,hj]
      ring
    have hlo : h≤r := by
      by_contra! bad
      have P := Nat.pow_lt_pow_right (by decide : 1<2) bad
      have Q := Nat.le_of_dvd (by positivity : 0<1+2^r) D
      omega
    let t := r-h
    have hrt : r=h+t := by dsimp [t]; omega
    have ht : t<h := by dsimp [t]; omega
    have hs : 2^h+1 ∣ 2^r+2^t := by
      refine ⟨2^t,?_⟩
      rw [hrt,pow_add]
      ring
    have hd := Nat.dvd_sub hs D
    have hp : 0<(2:ℕ)^t := by positivity
    rw [show 2^r+2^t-(1+2^r)=2^t-1 by omega] at hd
    have htz : t=0 := by
      by_contra hn
      have H := Nat.one_lt_pow hn (by decide : 1<2)
      have Q := Nat.le_of_dvd (by omega : 0<2^t-1) hd
      have P := Nat.pow_lt_pow_right (by decide : 1<2) ht
      omega
    exact ⟨0,by omega⟩

def alternatingQuotient (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => alternatingQuotient h j+2^((2*j+1)*h)*(2^h-1)

theorem alternating_quotient_mul (h j : ℕ) :
    (2^h+1)*alternatingQuotient h j=1+2^((2*j+1)*h) := by
  induction j with
  | zero => simp [alternatingQuotient,add_comm]
  | succ j ih =>
    rw [alternatingQuotient,mul_add,ih,show (2*(j+1)+1)*h=(2*j+1)*h+2*h by ring,
      pow_add,←two_sq_identity h]
    ring

theorem mersenne_weight (h : ℕ) : s2 (2^h-1)=h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hp : 0<(2:ℕ)^h := by positivity
    have hh : 2^h-1<2^h := by omega
    have Q := separated_weight (y:=1) hh
    have he : 2^(h+1)-1=(2^h-1)+2^h := by rw [pow_succ]; omega
    have h1 : s2 1=1 := by decide
    simpa [he,ih,h1] using Q

private theorem alternating_quotient_pos (h j : ℕ) : 0<alternatingQuotient h j := by
  induction j with
  | zero => simp [alternatingQuotient]
  | succ j ih => rw [alternatingQuotient]; omega

theorem alternating_quotient_weight {h : ℕ} (hh : 0<h) (j : ℕ) :
    s2 (alternatingQuotient h j)=1+j*h := by
  induction j with
  | zero => simpa [alternatingQuotient] using (show s2 1=1 by decide)
  | succ j ih =>
    have H := alternating_quotient_mul h j
    have P := Nat.one_lt_pow (Nat.ne_of_gt hh) (by decide : 1<2)
    have Qpos := alternating_quotient_pos h j
    have hsep : alternatingQuotient h j<2^((2*j+1)*h) := by
      nlinarith only [H,P,Qpos,
        Nat.mul_le_mul_right (alternatingQuotient h j) (show 3≤2^h+1 by omega)]
    rw [alternatingQuotient,separated_weight hsep,ih,mersenne_weight]
    ring

theorem odd_binomial_weight_two {h b : ℕ} (hh : 0<h) (hb : Odd b)
    (hw : s2 ((2^h+1)*b)=2) :
    ∃ j : ℕ, b=alternatingQuotient h j ∧ s2 b=1+j*h := by
  obtain ⟨t,ht⟩ : ∃ t, h=t+1 := ⟨h-1,by omega⟩
  have ho : Odd (2^h+1) := ⟨2^t,by rw [ht,pow_succ]; ring⟩
  let n := (2^h+1)*b
  have hn := Nat.odd_iff.mp (ho.mul hb)
  have hpos : 0<n := by dsimp [n]; omega
  have hrec : s2 n=n%2+s2 (n/2) := by
    unfold s2
    rw [Nat.digits_def' (by decide : 1<2) hpos,List.sum_cons]
  have hw' : s2 n=2 := hw
  change n%2=1 at hn
  obtain ⟨e,he⟩ := (weight_one_iff (n/2)).mp (by omega)
  have H : n=1+2^(e+1) := by rw [pow_succ (2:ℕ) e]; omega
  have D : 2^h+1 ∣ 1+2^(e+1) := ⟨b,H.symm⟩
  obtain ⟨j,hj⟩ := binomial_dvd_exponent hh D
  have Eq : b=alternatingQuotient h j := by
    have E := alternating_quotient_mul h j
    rw [←hj,←H] at E
    exact Nat.eq_of_mul_eq_mul_left (by positivity) E.symm
  exact ⟨j,Eq,Eq ▸ alternating_quotient_weight hh j⟩

end A261593Weight

#print axioms A261593Weight.binomial_dvd_exponent
#print axioms A261593Weight.mersenne_weight
#print axioms A261593Weight.odd_binomial_weight_two
