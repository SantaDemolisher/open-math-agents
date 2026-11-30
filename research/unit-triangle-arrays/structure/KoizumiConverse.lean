import KoizumiSampling
import KoizumiApexCorrection

namespace KoizumiConverse
open Set Metric MeasureTheory KoizumiCornerBounds KoizumiOpenSquares
open KoizumiEuclideanTransfer KoizumiSampling KoizumiApexCorrection

private theorem scaled_det (a b c : Site) (h : ℝ) :
    area2 (point h a) (point h b) (point h c)=h^2*(det a b c:ℝ) := by
  simp [area2,point,det];ring

private theorem scaled_size (a b : Site) (h : ℝ) (hh : 0<h) :
    max |(point h b).1-(point h a).1| |(point h b).2-(point h a).2| = h*(size a b:ℝ) := by
  dsimp [point,size];push_cast
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos hh,mul_max_of_nonneg _ _ hh.le]

theorem compact_sampling {K : Set Pt} (hk : IsCompact K)
    (avoid : ∀ p∈K, ∀ q∈K, ∀ r∈K, |area2 p q r|/2 ≠ 1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (N : ℕ) (h : ℝ), 0<h → h^2*N=1 → 5*h<δ →
      ∃ F : Finset Site, volume K ≤ (F.card:ENNReal)*(ENNReal.ofReal h)^2 ∧
        ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*diameterSq a b c < (|det a b c|-2*(N:ℤ))^2 := by
  let f := fun t : Pt × Pt × Pt => area2 t.1 t.2.1 t.2.2
  have cf : Continuous f := by unfold f area2;fun_prop
  have thin : K ×ˢ (K ×ˢ K) ⊆ {t : Pt × Pt × Pt | f t ≠ 2} := by
    intro t ht eq
    exact avoid _ ht.1 _ ht.2.1 _ ht.2.2 (by change f t=2 at eq;change |f t|/2=1;rw [eq];norm_num)
  obtain ⟨δ,hδ,safe⟩ := (hk.prod (hk.prod hk)).exists_thickening_subset_open
    (isOpen_ne_fun cf continuous_const) thin
  refine ⟨δ,hδ,?_⟩
  intro N h hh norm small
  obtain ⟨F,measureF,near⟩ := occupied K hk h hh
  refine ⟨F,measureF,from_base_gaps ?_⟩
  intro a ha b hb c hc
  by_contra! bad
  have badR : |(det a b c:ℝ)-2*(N:ℝ)|≤4*(size a b:ℝ) := by exact_mod_cast bad
  have gp : |area2 (point h a) (point h b) (point h c)-2| ≤
      (4*h)*max |(point h b).1-(point h a).1| |(point h b).2-(point h a).2| := by
    rw [scaled_det,scaled_size _ _ _ hh,
      show h^2*(det a b c:ℝ)-2 = h^2*((det a b c:ℝ)-2*N) by linarith only [norm],
      abs_mul,abs_of_nonneg (sq_nonneg h)]
    nlinarith only [mul_le_mul_of_nonneg_left badR (sq_nonneg h)]
  obtain ⟨s,hs,area⟩ := correct (by positivity) gp
  obtain ⟨p,hp,ap⟩ := near a ha
  obtain ⟨q,hq,bq⟩ := near b hb
  obtain ⟨r,hr,cr⟩ := near c hc
  have sr : dist s r < δ := by linarith [dist_triangle s (point h c) r]
  apply safe (show (point h a,point h b,s) ∈ thickening δ (K ×ˢ (K ×ˢ K)) from ?_) area
  exact mem_thickening_iff.mpr ⟨(p,q,r),⟨hp,hq,hr⟩,by
    rw [Prod.dist_eq];apply max_lt
    · change dist (point h a) p<δ;linarith
    · change dist (point h b,s) (q,r)<δ
      rw [Prod.dist_eq];exact max_lt (show dist (point h b) q<δ by linarith) sr⟩

end KoizumiConverse
