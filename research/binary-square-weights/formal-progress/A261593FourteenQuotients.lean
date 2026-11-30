import A261593ThreeAPHeavyEnds
import A261593BinomialResidual

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight A261593Residual

/-- The odd number d>1 cannot divide any power of two. -/
private theorem not_power_dvd {d : ℕ} (od : Odd d) (hd : 1 < d) (v : ℕ) :
    ¬d∣2^v := by
  intro div
  obtain ⟨j,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  have rem := Nat.odd_iff.mp od
  cases j with
  | zero => change d=1 at eq; omega
  | succ j => rw [pow_succ] at eq; omega

theorem quotient_two {d b k L inv : ℕ} {ok : ℕ → Prop}
    (od : Odd d) (ob : Odd b) (hd : 0 < d) (wb : s2 b=k) (prod : s2 (d*b)=2)
    (I : d*inv ≡ 1 [MOD 2^L]) (cap : k < s2 (inv%2^L))
    (tab : ∀ t : Fin L, let n:=1+2^(t:ℕ); d∣n → s2 (n/d)=k → ok (n/d)) : ok b := by
  obtain ⟨t,eq⟩ := odd_weight_two_form (od.mul ob) prod
  have low : t < L := by
    by_contra! big
    have Q : d*b ≡ 1 [MOD 2^L] := by
      rw [eq]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow (2:ℕ) big)).add_left 1
    have res := low_quotient_residue Q I
    simp only [one_mul] at res
    omega
  have div : d∣1+2^t := ⟨b,eq.symm⟩
  have e : (1+2^t)/d=b := by rw [←eq,Nat.mul_div_cancel_left _ hd]
  have fin := tab ⟨t,low⟩ div (by simpa only [e] using wb)
  simpa only [e] using fin

/-- Finite three-bit product enumeration with two independently certified
modular-inverse cutoffs; works for every fixed odd multiplier d>1. -/
theorem quotient_three {d b k U V inv : ℕ} {ok : ℕ → Prop}
    (od : Odd d) (ob : Odd b) (hd : 1 < d) (wb : s2 b=k) (prod : s2 (d*b)=3)
    (invU : d*inv ≡ 1 [MOD 2^U]) (invV : d*inv ≡ 1 [MOD 2^V])
    (capU : k < s2 (inv%2^U))
    (capV : ∀ u : Fin U, 0 < (u:ℕ) → ¬d∣1+2^(u:ℕ) →
      k < s2 ((1+2^(u:ℕ))*inv%2^V))
    (tab : ∀ u : Fin U, ∀ v : Fin V, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
      let n := 1+2^(u:ℕ)+2^(v:ℕ)
      d∣n → s2 (n/d)=k → ok (n/d)) : ok b := by
  obtain ⟨u,v,hu,huv,eq⟩ := odd_weight_three_form (od.mul ob) prod
  have P : ∀ {r t : ℕ}, r ≤ t → (2:ℕ)^t ≡ 0 [MOD 2^r] :=
    fun h => Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ h)
  have uLt : u < U := by
    by_contra! big
    have Q : d*b ≡ 1 [MOD 2^U] := by
      rw [eq]; simpa using (((P big).add_left 1).add (P (show U ≤ v by omega)))
    have low := low_quotient_residue Q invU
    simp only [one_mul] at low
    omega
  have div : d∣1+2^u+2^v := ⟨b,eq.symm⟩
  have nd : ¬d∣1+2^u := by
    intro dv
    exact not_power_dvd od hd v ((Nat.dvd_add_iff_right dv).mpr div)
  have vLt : v < V := by
    by_contra! big
    have Q : d*b ≡ 1+2^u [MOD 2^V] := by rw [eq]; simpa using (P big).add_left (1+2^u)
    have low := low_quotient_residue Q invV
    have high := capV ⟨u,uLt⟩ hu nd
    change k < s2 ((1+2^u)*inv%2^V) at high
    omega
  have back : (1+2^u+2^v)/d=b := by rw [←eq,Nat.mul_div_cancel_left _ (by omega : 0 < d)]
  have fin := tab ⟨u,uLt⟩ ⟨v,vLt⟩ hu huv div (by simpa only [back] using wb)
  simpa only [back] using fin

end A261593Fourteen
#print axioms A261593Fourteen.quotient_three
