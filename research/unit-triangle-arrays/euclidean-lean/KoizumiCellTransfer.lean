import KoizumiOpenSquares

namespace KoizumiCellTransfer
open Set MeasureTheory KoizumiOpenSquares KoizumiCornerBounds

def tile (h : ℝ) (a : Site) : Set Pt :=
  Ioo (h*a.1) (h*((a.1:ℝ)+1)) ×ˢ Ioo (h*a.2) (h*((a.2:ℝ)+1))

def board (F : Finset Site) (h : ℝ) := ⋃ a ∈ F, tile h a

theorem open_board (F : Finset Site) (h : ℝ) : IsOpen (board F h) :=
  isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_Ioo.prod isOpen_Ioo))

private theorem same_index {h x : ℝ} (hp : 0<h) {i j : ℤ}
    (hi : x∈Ioo (h*i) (h*((i:ℝ)+1))) (hj : x∈Ioo (h*j) (h*((j:ℝ)+1))) : i=j := by
  have bound {a b : ℤ} (hab : a<b) : h*((a:ℝ)+1)≤h*b :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (show a+1≤b by omega)) hp.le
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim ((not_lt_of_ge (hi.2.le.trans (bound lt))) hj.1)
  · exact eq
  · exact False.elim ((not_lt_of_ge (hj.2.le.trans (bound gt))) hi.1)

theorem area_board (F : Finset Site) {h : ℝ} (hp : 0<h) :
    volume (board F h)=(F.card:ENNReal)*(ENNReal.ofReal h)^2 := by
  have dis : (↑F : Set Site).PairwiseDisjoint (tile h) := by
    intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro p h₁ h₂
    exact hab (Prod.ext (same_index hp h₁.1 h₂.1) (same_index hp h₁.2 h₂.2))
  have one (a : Site) : volume (tile h a)=(ENNReal.ofReal h)^2 := by
    rw [tile,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
    rw [show h*((a.1:ℝ)+1)-h*a.1=h by ring,show h*((a.2:ℝ)+1)-h*a.2=h by ring,sq]
  unfold board
  rw [measure_biUnion_finset dis (fun _ _ => measurableSet_Ioo.prod measurableSet_Ioo)]
  simp [one,nsmul_eq_mul]

private theorem represent {F : Finset Site} {h : ℝ} (hh : 0<h) {p : Pt} (hp : p∈board F h) :
    ∃ a∈F, ∃ u : Pt, inside u ∧ p=(h*(box a u).1,h*(box a u).2) := by
  obtain ⟨a,ha⟩ := mem_iUnion.mp hp
  obtain ⟨ha,hp⟩ := mem_iUnion.mp ha
  let u : Pt := (p.1/h-a.1,p.2/h-a.2)
  have one {x : ℝ} {i : ℤ} (hi : x∈Ioo (h*i) (h*((i:ℝ)+1))) :
      0<x/h-i ∧ x/h-i<1 := by
    constructor
    · apply sub_pos.mpr
      exact (lt_div_iff₀ hh).mpr (by linarith only [hi.1])
    · have := (div_lt_iff₀ hh).mpr (show x<((i:ℝ)+1)*h by linarith only [hi.2])
      linarith
  refine ⟨a,ha,u,⟨(one hp.1).1,(one hp.1).2,(one hp.2).1,(one hp.2).2⟩,?_⟩
  apply Prod.ext <;> dsimp [u,box] <;> field_simp <;> ring

theorem board_avoids {F : Finset Site} {h : ℝ} (hh : 0<h) (T : ℤ)
    (gap : ∀ a∈F, ∀ b∈F, ∀ c∈F, widthSum a b c < |det a b c-T|) :
    ∀ p∈board F h, ∀ q∈board F h, ∀ r∈board F h, area2 p q r ≠ h^2*T := by
  rintro p hp q hq r hr
  obtain ⟨a,ha,u,hu,rfl⟩ := represent hh hp
  obtain ⟨b,hb,v,hv,rfl⟩ := represent hh hq
  obtain ⟨c,hc,w,hw,rfl⟩ := represent hh hr
  have ne := open_avoids a b c u v w hu hv hw T (gap a ha b hb c hc)
  have sc (A B C : Pt) :
      area2 (h*A.1,h*A.2) (h*B.1,h*B.2) (h*C.1,h*C.2)=h^2*area2 A B C := by
    unfold area2;ring
  rw [sc]
  exact fun eq => ne (mul_left_cancel₀ (pow_ne_zero 2 hh.ne') eq)

/-- Every finite axis-span-avoiding lattice set gives an open measurable
unit-area-triangle avoider with measure exactly its cardinality divided by N. -/
theorem scaled_witness (F : Finset Site) (N : ℕ) (hN : 0<N)
    (gap : ∀ a∈F, ∀ b∈F, ∀ c∈F, widthSum a b c < |det a b c-2*(N:ℤ)|) :
    ∃ U : Set Pt, IsOpen U ∧ volume U = ENNReal.ofReal ((F.card:ℝ)/N) ∧
      ∀ p∈U, ∀ q∈U, ∀ r∈U, |area2 p q r|/2 ≠ 1 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let h := 1/Real.sqrt (N:ℝ)
  have hh : 0<h := by dsimp [h];positivity
  have hs : h^2 = 1/(N:ℝ) := by dsimp [h];rw [div_pow,one_pow,Real.sq_sqrt hn.le]
  refine ⟨board F h,open_board F h,?_,?_⟩
  · rw [area_board F hh,← ENNReal.ofReal_pow hh.le,hs]
    simp only [div_eq_mul_inv,one_mul,ENNReal.ofReal_mul (Nat.cast_nonneg F.card), ENNReal.ofReal_natCast]
  · intro p hp q hq r hr eq
    have detne := board_avoids hh (2*(N:ℤ)) gap
    have scale : h^2*((2*(N:ℤ):ℤ):ℝ)=2 := by rw [hs];push_cast;field_simp
    simp only [scale] at detne
    have val : |area2 p q r|=2 := by linarith
    rcases abs_choice (area2 p q r) with pos|neg
    · exact detne p hp q hq r hr (pos.symm.trans val)
    · have swap : area2 q p r = -area2 p q r := by unfold area2;ring
      exact detne q hq p hp r hr (by linarith)

end KoizumiCellTransfer
