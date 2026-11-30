import A261593InverseObstructions
import Mathlib.Data.Nat.Prime.Basic

/-! For all small h the inverse modulo 2^22 excludes u≥22. For u < 22
the inverse modulo 2^25 excludes v≥25, including an odd-divisor check. -/

namespace A261593Residual

open OMA.S_oeis_a261593 A261593Weight

private def inverse25 : ℕ→ℕ
  | 2 => 13421773
  | 3 => 14913081
  | 4 => 15790321
  | 5 => 1016801
  | 6 => 16519105
  | 7 => 31473537
  | _ => 0

private theorem inverses (h : Fin 8) (hh : 2≤(h:ℕ)) :
    ((2^(h:ℕ)+1)*inverse25 h) % 2^22=1 ∧ ((2^(h:ℕ)+1)*inverse25 h) % 2^25=1 ∧
      8 < s2 (inverse25 h % 2^22) := by
  revert h
  decide +kernel

private theorem low_table (h : Fin 8) (u : Fin 22) (hh : 2≤(h:ℕ)) (hu : 0 < (u:ℕ))
    (nd : ¬(2^(h:ℕ)+1)∣1+2^(u:ℕ)) :
    8 < s2 ((1+2^(u:ℕ))*inverse25 h % 2^25) := by
  revert h u
  decide +kernel

private theorem final_table (h : Fin 8) (u : Fin 22) (v : Fin 25) (hh : 2≤(h:ℕ))
    (hu : 0 < (u:ℕ)) (huv : (u:ℕ)<(v:ℕ))
    (dv : (2^(h:ℕ)+1)∣1+2^(u:ℕ)+2^(v:ℕ)) :
    let b := (1+2^(u:ℕ)+2^(v:ℕ))/(2^(h:ℕ)+1)
    s2 b=8 → s2 (b^2)≠4 := by
  revert u v
  fin_cases h <;> decide +kernel

theorem low_quotient_residue {b a n inv L : ℕ}
    (H : a*b ≡ n [MOD 2^L]) (I : a*inv ≡ 1 [MOD 2^L]) :
    s2 ((n*inv)%2^L) ≤ s2 b := by
  have Q : b ≡ n*inv [MOD 2^L] := by
    calc
      b ≡ b*(a*inv) [MOD 2^L] := by simpa only [mul_one] using I.symm.mul_left b
      _ ≡ n*inv [MOD 2^L] := by simpa only [mul_assoc,mul_comm a b] using H.mul_right inv
  change b%2^L=(n*inv)%2^L at Q
  rw [←Q]
  exact weight_low_bits b L

theorem trinomial_small_exclusion {h u v b : ℕ} (hh : 2 ≤ h) (hl : h ≤ 7) (hu : 0 < u) (huv : u < v)
    (eq : (2^h+1)*b=1+2^u+2^v) (hw : s2 b=8) : s2 (b^2)≠4 := by
  let a := (2:ℕ)^h+1
  have H := inverses ⟨h,by omega⟩ hh
  obtain ⟨hI22,hI25,hW⟩ := H
  have I22 : a*inverse25 h ≡ 1 [MOD 2^22] := hI22
  have I25 : a*inverse25 h ≡ 1 [MOD 2^25] := hI25
  have P : ∀ {r t : ℕ}, r ≤ t → (2:ℕ)^t ≡ 0 [MOD 2^r] :=
    fun hrt => Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hrt)
  have U : u < 22 := by
    by_contra! hn
    have Q : a*b ≡ 1 [MOD 2^22] := by
      change (2^h+1)*b ≡ 1 [MOD 2^22]
      rw [eq]
      simpa using (((P hn).add_left 1).add (P (show 22 ≤ v by omega)))
    have L := low_quotient_residue Q I22
    simp only [one_mul] at L
    change 8 < s2 (inverse25 h % 2^22) at hW
    omega
  have DV : a∣1+2^u+2^v := ⟨b,eq.symm⟩
  have nd : ¬a∣1+2^u := by
    intro d
    have dp := (Nat.dvd_add_iff_right d).mpr DV
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dp
    have hPow : 1 < (2:ℕ)^h := Nat.one_lt_pow (by omega) (by decide)
    have oa : Odd a := by
      refine ⟨2^(h-1),?_⟩
      dsimp only [a]
      rw [show (2:ℕ)^h=2^(h-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ h)]]
      ring
    have mo := Nat.odd_iff.mp oa
    cases j with
    | zero => change a=1 at hj; dsimp [a] at hj; omega
    | succ j => rw [pow_succ] at hj; omega
  have V : v < 25 := by
    by_contra! hn
    have Q : a*b ≡ 1+2^u [MOD 2^25] := by
      change (2^h+1)*b ≡ 1+2^u [MOD 2^25]
      rw [eq]
      simpa using (P hn).add_left (1+2^u)
    have L := low_quotient_residue Q I25
    have G := low_table ⟨h,by omega⟩ ⟨u,U⟩ hh hu nd
    change 8 < s2 ((1+2^u)*inverse25 h % 2^25) at G
    omega
  have F := final_table ⟨h,by omega⟩ ⟨u,U⟩ ⟨v,V⟩ hh hu huv DV
  change s2 ((1+2^u+2^v)/a)=8 → s2 (((1+2^u+2^v)/a)^2)≠4 at F
  have E : (1+2^u+2^v)/a=b := by rw [←eq,Nat.mul_div_cancel_left _ (show 0 < a by dsimp [a]; positivity)]
  rw [E] at F
  exact F hw

end A261593Residual

#print axioms A261593Residual.trinomial_small_exclusion
