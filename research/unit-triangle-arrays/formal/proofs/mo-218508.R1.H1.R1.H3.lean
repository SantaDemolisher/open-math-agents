import OMAReductions.R_mo_218508_R1_H1_R1

namespace SquareTriangleDiameter

open Metric Set OMA.S_mo_218508

abbrev Plane := ℝ × ℝ

private theorem square_mem {a x : Plane} {e : ℝ} (hx : |x.1-a.1| ≤ e)
    (hy : |x.2-a.2| ≤ e) : x ∈ closedBall a e := by
  rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  exact ⟨hx,hy⟩

private theorem signs (d : ℝ) : ∃ s : ℝ, |s| = 1 ∧ s*d = |d| := by
  by_cases h : 0 ≤ d
  · exact ⟨1,by norm_num,by simp [abs_of_nonneg h]⟩
  · exact ⟨-1,by norm_num,by simp [abs_of_neg (lt_of_not_ge h)]⟩

/-- Two congruent axis-parallel squares already force an exact unit triangle
when their centres are sufficiently far apart in the taxicab metric. -/
theorem two_squares (a b : Plane) {e : ℝ} (he : 0 < e)
    (far : 1 ≤ e * (|b.1-a.1| + |b.2-a.2| + 2*e)) :
    ∃ p ∈ closedBall a e, ∃ q ∈ closedBall a e, ∃ r ∈ closedBall b e,
      |cross p q r| / 2 = 1 := by
  obtain ⟨s,hs,hsd⟩ := signs (b.1-a.1)
  obtain ⟨t,ht,htd⟩ := signs (b.2-a.2)
  have hss : s*s=1 := by
    calc
      s*s = |s|^2 := by rw [sq_abs]; ring
      _ = 1 := by rw [hs]; norm_num
  have htt : t*t=1 := by
    calc
      t*t = |t|^2 := by rw [sq_abs]; ring
      _ = 1 := by rw [ht]; norm_num
  let M := e * (|b.1-a.1| + |b.2-a.2| + 2*e)
  have hM : 1 ≤ M := far
  have hpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let u := M⁻¹
  have hu0 : 0 < u := inv_pos.mpr hpos
  have hu1 : u ≤ 1 := (inv_le_one₀ hpos).2 hM
  have hz : |1-2*u| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  let p : Plane := (a.1+s*e, a.2-t*e)
  let q : Plane := (a.1+s*e*(1-2*u), a.2-t*e*(1-2*u))
  let r : Plane := (b.1+s*e,b.2+t*e)
  have bx (z : ℝ) (hh : |z|=1) : |z*e| ≤ e := by
    simp [abs_mul,hh,abs_of_pos he]
  have by' (z : ℝ) (hh : |z|=1) : |z*e*(1-2*u)| ≤ e := by
    rw [abs_mul,abs_mul,hh,abs_of_pos he,one_mul]
    exact (mul_le_mul_of_nonneg_left hz he.le).trans_eq (mul_one e)
  refine ⟨p, square_mem ?_ ?_,q,square_mem ?_ ?_,r,square_mem ?_ ?_,?_⟩
  · simpa [p] using bx s hs
  · change |a.2 - t*e - a.2| ≤ e
    rw [show a.2 - t*e - a.2 = -(t*e) by ring, abs_neg]
    exact bx t ht
  · simpa [q] using by' s hs
  · change |a.2 - t*e*(1-2*u) - a.2| ≤ e
    rw [show a.2 - t*e*(1-2*u) - a.2 = -(t*e*(1-2*u)) by ring, abs_neg]
    exact by' t ht
  · simpa [r] using bx s hs
  · simpa [r] using bx t ht
  · have hcross : cross p q r = -2*s*t*u*M := by
      dsimp [cross,p,q,r,M]
      rw [← hsd,← htd]
      linear_combination (norm := ring) 2*t*u*e*(b.1-a.1)*hss + 2*s*u*e*(b.2-a.2)*htt
    rw [hcross]
    simp only [abs_mul,abs_of_pos hu0,abs_of_pos hpos,hs,ht,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
      mul_one]
    dsimp [u]
    field_simp [ne_of_gt hpos]

end SquareTriangleDiameter

theorem OMA.solution : OMA.R_mo_218508_R1_H1_R1.H3 := by
  intro a b e he far
  exact SquareTriangleDiameter.two_squares a b he far
