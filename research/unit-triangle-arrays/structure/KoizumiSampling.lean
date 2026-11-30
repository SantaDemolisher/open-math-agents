import KoizumiEuclideanTransfer
import KoizumiClosedGrid

namespace KoizumiSampling
open KoizumiCornerBounds KoizumiOpenSquares Metric Set MeasureTheory

def point (h : ℝ) (a : Site) : Pt := (h*a.1,h*a.2)
noncomputable def index (h : ℝ) (p : Pt) : Site := (⌊p.1/h⌋,⌊p.2/h⌋)

private theorem coordinate {h : ℝ} (hh : 0<h) (x : ℝ) :
    h*(⌊x/h⌋:ℤ)≤x ∧ x≤h*((⌊x/h⌋:ℤ)+1:ℝ) := by
  constructor
  · have := (le_div_iff₀ hh).mp (Int.floor_le (x/h))
    linarith
  · have := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x/h))
    linarith

theorem occupied (K : Set Pt) (hk : IsCompact K) (h : ℝ) (hh : 0<h) :
    ∃ F : Finset Site, volume K ≤ (F.card:ENNReal)*(ENNReal.ofReal h)^2 ∧
      ∀ a∈F, ∃ x∈K, dist (point h a) x ≤ h := by
  classical
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall (0:Pt)
  let lo : ℤ := ⌊-R/h⌋
  let hi : ℤ := ⌊R/h⌋
  let axis := Finset.Icc lo hi
  let F := (axis ×ˢ axis).filter (fun a => ∃ x∈K, index h x=a)
  have mem {x : Pt} (hx : x∈K) : index h x∈F := by
    have hb : |x.1|≤R ∧ |x.2|≤R := by
      have h : dist x (0:Pt)≤R := hR hx
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at h
      simpa only [Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff] using h
    have one {z : ℝ} (hz : |z|≤R) : ⌊z/h⌋∈axis := by
      apply Finset.mem_Icc.mpr
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hz).1 hh.le),
        Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hz).2 hh.le)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨one hb.1,one hb.2⟩,x,hx,rfl⟩
  have cov : K ⊆ ⋃ a∈F, KoizumiClosedGrid.tile h a := by
    intro x hx
    exact mem_iUnion.mpr ⟨index h x,mem_iUnion.mpr ⟨mem hx,coordinate hh x.1,coordinate hh x.2⟩⟩
  refine ⟨F,(measure_mono cov).trans_eq (KoizumiClosedGrid.area F hh),?_⟩
  intro a ha
  obtain ⟨_,x,hx,rfl⟩ := Finset.mem_filter.mp ha
  refine ⟨x,hx,?_⟩
  have one (z : ℝ) : |h*(⌊z/h⌋:ℤ)-z|≤h := by
    obtain ⟨low,up⟩ := coordinate hh z
    rw [abs_of_nonpos (by linarith)];linarith
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le (one _) (one _)

end KoizumiSampling
