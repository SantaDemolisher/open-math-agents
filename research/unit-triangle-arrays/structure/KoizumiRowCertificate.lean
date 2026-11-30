import Mathlib

namespace KoizumiRowCertificate
open Set Relation

/-- An allowed projection step reaches an occupied height within four lattice levels. -/
def next (Y : Set ℤ) (u v : ℤ) := v∈Y ∧ |v-u|≤4

theorem row_bound {Y : Set ℤ} {y h w N : ℤ} (w₀ : 0≤w) (hy : y∈Y) (hn : 0<N)
    (gap : ∀ z∈Y, 2*max w |z-y| < |w*|z-y|-2*N|)
    (chain : ReflTransGen (next Y) y h) : (w+1)*(|h-y|+1)≤2*N := by
  have low : ∀ z, ReflTransGen (next Y) y z → z∈Y ∧ w*|z-y|+2*w<2*N := by
    intro z reach
    induction reach with
    | refl =>
      have g := gap y hy
      have ww : max w 0=w := max_eq_left w₀
      simp only [sub_self,abs_zero,mul_zero,zero_sub,abs_neg,abs_of_nonneg (by omega : 0≤2*N),ww] at g
      exact ⟨hy,by simpa using g⟩
    | @tail a b prev st ih =>
      obtain ⟨hb,step⟩ := st
      have g := gap b hb
      have diff : |b-y|≤|a-y|+4 := by
        have tri := abs_add_le (b-a) (a-y)
        rw [show b-a+(a-y)=b-y by ring] at tri
        omega
      have moved := mul_le_mul_of_nonneg_left diff w₀
      have g' : 2*w < |w*|b-y|-2*N| := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)) g
      rcases lt_abs.mp g' with high|below
      · exfalso
        nlinarith only [ih.2,moved,high]
      · exact ⟨hb,by omega⟩
  obtain ⟨hh,l⟩ := low h chain
  have g := gap h hh
  rw [abs_of_neg (by linarith only [w₀,l] : w*|h-y|-2*N<0)] at g
  have gs : w*|h-y| + 2*max w |h-y| +1 ≤ 2*N := by omega
  nlinarith only [gs,le_max_left w |h-y|,le_max_right w |h-y|]

end KoizumiRowCertificate
