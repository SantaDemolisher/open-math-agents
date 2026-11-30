import KoizumiEuclideanTransfer

namespace KoizumiApexCorrection
open KoizumiOpenSquares KoizumiCornerBounds KoizumiEuclideanTransfer

theorem correct {p q r : Pt} {T e : ℝ} (he : 0≤e)
    (gap : |area2 p q r-T|≤e*max |q.1-p.1| |q.2-p.2|) :
    ∃ s : Pt, dist s r≤e ∧ area2 p q s=T := by
  let d := T-area2 p q r
  have hd : |d|≤e*max |q.1-p.1| |q.2-p.2| := by simpa [d,abs_sub_comm] using gap
  rcases le_total |q.1-p.1| |q.2-p.2| with h|h
  · rw [max_eq_right h] at hd
    by_cases hz : q.2-p.2=0
    · have hd0 : d=0 := by simpa [hz] using hd
      exact ⟨r,by simpa using he,by dsimp [d] at hd0;linarith⟩
    have eb : |d/(q.2-p.2)|≤e := by rw [abs_div];exact (div_le_iff₀ (abs_pos.mpr hz)).2 hd
    refine ⟨(r.1-d/(q.2-p.2),r.2),?_,?_⟩
    · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq];simpa using max_le eb he
    · dsimp [d,area2];field_simp;ring
  · rw [max_eq_left h] at hd
    by_cases hz : q.1-p.1=0
    · have hd0 : d=0 := by simpa [hz] using hd
      exact ⟨r,by simpa using he,by dsimp [d] at hd0;linarith⟩
    have eb : |d/(q.1-p.1)|≤e := by rw [abs_div];exact (div_le_iff₀ (abs_pos.mpr hz)).2 hd
    refine ⟨(r.1,r.2+d/(q.1-p.1)),?_,?_⟩
    · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq];simpa using max_le he eb
    · dsimp [d,area2];field_simp;ring

def size (a b : Site) : ℤ := max |b.1-a.1| |b.2-a.2|

theorem cycle (a b c : Site) : det b c a=det a b c := by unfold det;ring

private theorem distance_le (a b : Site) : distanceSq a b ≤ 2*(size a b)^2 := by
  have hx : |b.1-a.1| ≤ size a b := le_max_left .. 
  have hy : |b.2-a.2| ≤ size a b := le_max_right ..
  have x := mul_self_le_mul_self (abs_nonneg _) hx
  have y := mul_self_le_mul_self (abs_nonneg _) hy
  rw [← sq,← sq,sq_abs] at x y
  dsimp [distanceSq];nlinarith

theorem from_base_gaps {F : Finset Site} {T : ℤ}
    (all : ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*size a b < |det a b c-T|) :
    ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*diameterSq a b c < (|det a b c|-T)^2 := by
  have signed (a b c : Site) (ha : a∈F) (hb : b∈F) (hc : c∈F) :
      4*diameterSq a b c < (det a b c-T)^2 := by
    have one (i j k : Site) (hi : i∈F) (hj : j∈F) (hk : k∈F) :
        4*distanceSq i j < (det i j k-T)^2 := by
      have gap := all i hi j hj k hk
      have nn : 0 ≤ size i j := (abs_nonneg _).trans (le_max_left ..)
      have strict := mul_self_lt_mul_self (show 0≤4*size i j by positivity) gap
      rw [← sq,← sq,sq_abs] at strict
      nlinarith [distance_le i j,sq_nonneg (size i j)]
    have h₁ := one _ _ _ ha hb hc
    have h₂ := one _ _ _ hb hc ha
    have h₃ := one _ _ _ hc ha hb
    rw [cycle a b c] at h₂
    rw [cycle b c a,cycle a b c] at h₃
    dsimp [diameterSq];simp only [max_def];split_ifs <;> assumption
  intro a ha b hb c hc
  rcases le_or_gt 0 (det a b c) with hp|hn
  · simpa [abs_of_nonneg hp] using signed a b c ha hb hc
  · have flip : det b a c = -det a b c := by unfold det;ring
    have symm (i j : Site) : distanceSq i j=distanceSq j i := by unfold distanceSq;ring
    have dflip : diameterSq b a c=diameterSq a b c := by
      unfold diameterSq;rw [symm b a,symm a c,symm c b,max_comm (distanceSq c a)]
    simpa [abs_of_neg hn,flip,dflip] using signed b a c hb ha hc

end KoizumiApexCorrection
