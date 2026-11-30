import A261593SeparatedBlocks
import Mathlib.Data.Nat.ModEq

/-! Exact finite obstructions for the remaining three-block endpoint-square branch. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem weight_low_bits (a L : ℕ) : s2 (a%2^L) ≤ s2 a := by
  have p : 0<(2:ℕ)^L := by positivity
  have H := separated_weight (Nat.mod_lt a p) (y:=a/2^L)
  rw [Nat.mod_add_div] at H
  omega

theorem product_inverse_low_bits {a b r L inverse : ℕ} (hr : L≤r) (hu : inverse<2^L)
    (hi : b*inverse ≡ 1 [MOD 2^L]) (he : a*b=1+2^r) :
    s2 inverse ≤ s2 a := by
  have hd : a*b ≡ 1 [MOD 2^L] := by
    change (a*b)%2^L=1%2^L
    rw [he,show r=L+(r-L) by omega,pow_add,Nat.add_mul_mod_self_left]
  have hm : a ≡ inverse [MOD 2^L] := by
    calc
      a ≡ a*(b*inverse) [MOD 2^L] := by simpa only [mul_one] using hi.symm.mul_left a
      _ ≡ inverse [MOD 2^L] := by simpa only [mul_assoc,one_mul] using hd.mul_right inverse
  change a%2^L=inverse%2^L at hm
  rw [Nat.mod_eq_of_lt hu] at hm
  rw [←hm]
  exact weight_low_bits a L

private def finiteObstruction (b L w : ℕ) : Prop :=
  ∀ e : Fin L, let m := 1+2^(e:ℕ)
    b ∣ m → ¬(s2 (m/b)=w ∧ s2 ((m/b)^2)=3 ∧ s2 (b^2+3*(m/b))=1)

private instance (b L w : ℕ) : Decidable (finiteObstruction b L w) := by
  unfold finiteObstruction
  infer_instance

private theorem from_inverse_obstruction {a b r L inverse w : ℕ} (hb : 0<b)
    (hu : inverse<2^L) (hi : b*inverse ≡ 1 [MOD 2^L]) (hw : w < s2 inverse)
    (fin : finiteObstruction b L w) (he : a*b=1+2^r)
    (hwa : s2 a=w) (hs : s2 (a^2)=3) (hm : s2 (b^2+3*a)=1) : False := by
  by_cases hr : L≤r
  · have H := product_inverse_low_bits hr hu hi he
    omega
  · have D : b∣1+2^r := he ▸ dvd_mul_left b a
    have A : (1+2^r)/b=a := by rw [←he,Nat.mul_div_cancel _ hb]
    exact fin ⟨r,by omega⟩ D (by simpa only [A] using And.intro hwa (And.intro hs hm))

theorem endpoint_inverse_exclusion {a b r : ℕ}
    (hb : b=3 ∨ b=11 ∨ b=43 ∨ b=171 ∨ b=683)
    (he : a*b=1+2^r) (hw : s2 a+s2 b=8)
    (hs : s2 (a^2)=3) (hm : s2 (b^2+3*a)=1) : False := by
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · have H : s2 3=2 := by decide
    exact from_inverse_obstruction (L:=12) (inverse:=2731) (w:=6) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) he (by omega) hs hm
  · have H : s2 11=3 := by decide
    exact from_inverse_obstruction (L:=10) (inverse:=931) (w:=5) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) he (by omega) hs hm
  · have H : s2 43=4 := by decide
    exact from_inverse_obstruction (L:=11) (inverse:=1667) (w:=4) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) he (by omega) hs hm
  · have H : s2 171=5 := by decide
    exact from_inverse_obstruction (L:=12) (inverse:=2563) (w:=3) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) he (by omega) hs hm
  · have H : s2 683=6 := by decide
    exact from_inverse_obstruction (L:=12) (inverse:=2051) (w:=2) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) he (by omega) hs hm

end A261593Weight

#print axioms A261593Weight.weight_low_bits
#print axioms A261593Weight.product_inverse_low_bits
#print axioms A261593Weight.endpoint_inverse_exclusion
