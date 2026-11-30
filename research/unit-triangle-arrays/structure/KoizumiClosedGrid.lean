import Mathlib

namespace KoizumiClosedGrid

open Set MeasureTheory

abbrev Cell := ℤ × ℤ
abbrev Plane := ℝ × ℝ

def tile (h : ℝ) (a : Cell) : Set Plane :=
  Icc (h*a.1) (h*(a.1+1)) ×ˢ Icc (h*a.2) (h*(a.2+1))

def halfTile (h : ℝ) (a : Cell) : Set Plane :=
  Ioc (h*a.1) (h*(a.1+1)) ×ˢ Ioc (h*a.2) (h*(a.2+1))

private theorem same_index {h u : ℝ} (he : 0<h) {i j : ℤ}
    (hi : u ∈ Ioc (h*i) (h*(i+1))) (hj : u ∈ Ioc (h*j) (h*(j+1))) : i=j := by
  have bound {a b : ℤ} (hab : a<b) : h*((a:ℝ)+1) ≤ h*b := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show a+1 ≤ b by omega)) he.le
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim ((not_lt_of_ge (hi.2.trans (bound lt))) hj.1)
  · exact eq
  · exact False.elim ((not_lt_of_ge (hj.2.trans (bound gt))) hi.1)

theorem area (F : Finset Cell) {h : ℝ} (he : 0<h) :
    volume (⋃ a ∈ F, tile h a) = (F.card : ENNReal) * (ENNReal.ofReal h)^2 := by
  have dis : (↑F : Set Cell).PairwiseDisjoint (halfTile h) := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro p pi pj
    exact ne (Prod.ext (same_index he pi.1 pj.1) (same_index he pi.2 pj.2))
  have areaO (a : Cell) : volume (halfTile h a) = (ENNReal.ofReal h)^2 := by
    rw [halfTile,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc]
    rw [show h*((a.1:ℝ)+1)-h*a.1 = h by ring,show h*((a.2:ℝ)+1)-h*a.2 = h by ring,sq]
  have areaC (a : Cell) : volume (tile h a) = (ENNReal.ofReal h)^2 := by
    rw [tile,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
    rw [show h*((a.1:ℝ)+1)-h*a.1 = h by ring,show h*((a.2:ℝ)+1)-h*a.2 = h by ring,sq]
  have small : (⋃ a ∈ F, halfTile h a) ⊆ ⋃ a ∈ F, tile h a := by
    intro p hp
    obtain ⟨a,hp⟩ := mem_iUnion.mp hp
    obtain ⟨ha,hp⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,⟨⟨hp.1.1.le,hp.1.2⟩,⟨hp.2.1.le,hp.2.2⟩⟩⟩⟩
  apply le_antisymm
  · calc
      _ ≤ ∑ a ∈ F, volume (tile h a) := measure_biUnion_finset_le _ _
      _ = _ := by simp [areaC,nsmul_eq_mul]
  · have m := measure_mono (μ := (volume : Measure Plane)) small
    rw [measure_biUnion_finset dis (fun _ _ => measurableSet_Ioc.prod measurableSet_Ioc)] at m
    simpa [areaO,nsmul_eq_mul] using m

end KoizumiClosedGrid
