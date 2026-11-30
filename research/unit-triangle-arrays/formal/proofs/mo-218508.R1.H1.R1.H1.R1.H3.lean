import OMAReductions.R_mo_218508_R1_H1_R1_H1_R1

namespace TrianglePacking
open Metric Set MeasureTheory OMA.R_mo_218508_R1_H1_R1_H1_R1

abbrev Pt := ℚ × ℚ
def gap (a b : Pt) := max |a.1-b.1| |a.2-b.2|

private theorem greedy (F : Finset Pt) (e : ℚ) (he : 0<e) :
    ∃ G : Finset Pt, G⊆F ∧ (∀ a∈G, ∀ b∈G, a≠b → e<gap a b) ∧
      ∀ a∈F, ∃ b∈G, gap a b ≤ e := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.rfl,by simp,by simp⟩
  | @insert x F hx ih =>
    obtain ⟨G,sub,sep,cover⟩ := ih
    by_cases h : ∃ b∈G, gap x b≤e
    · refine ⟨G,sub.trans (Finset.subset_insert _ _),sep,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|old
      · exact h
      · exact cover a old
    · push Not at h
      refine ⟨insert x G,Finset.insert_subset_insert _ sub,?_,?_⟩
      · intro a ha b hb ne
        rcases Finset.mem_insert.mp ha with rfl|aa <;> rcases Finset.mem_insert.mp hb with rfl|bb
        · exact False.elim (ne rfl)
        · exact h b bb
        · simpa only [gap,abs_sub_comm b.1 a.1,abs_sub_comm b.2 a.2] using h a aa
        · exact sep a aa b bb ne
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl|old
        · exact ⟨_,Finset.mem_insert_self _ _,by simpa [gap] using he.le⟩
        · obtain ⟨b,hb,close⟩ := cover a old
          exact ⟨b,Finset.mem_insert_of_mem hb,close⟩

private def pt (a : Pt) : ℝ × ℝ := ((a.1:ℝ),(a.2:ℝ))

private theorem square_area (a : Pt) (e : ℝ) (he : 0<e) :
    volume (closedBall (pt a) (2*e)) = ENNReal.ofReal (16*e^2) := by
  have eq : closedBall (pt a) (2*e) =
      closedBall (pt a).1 (2*e) ×ˢ closedBall (pt a).2 (2*e) := by
    ext x
    simp [Metric.mem_closedBall,Prod.dist_eq]
  rw [eq,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_closedBall,Real.volume_closedBall,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(2*e))]
  congr 1
  ring

theorem packing : H3 := by
  unfold H3
  dsimp only
  intro F e he
  obtain ⟨G,sub,sep,cover⟩ := greedy F e he
  refine ⟨G,sub,sep,?_⟩
  have positive : 0<(e:ℝ) := by exact_mod_cast he
  have inc : (⋃ a∈F, closedBall (pt a) (e:ℝ)) ⊆ ⋃ b∈G, closedBall (pt b) (2*(e:ℝ)) := by
    intro p hp
    obtain ⟨a,ha⟩ := mem_iUnion.mp hp
    obtain ⟨af,pa⟩ := mem_iUnion.mp ha
    obtain ⟨b,bg,close⟩ := cover a af
    have ab : dist (pt a) (pt b) ≤ (e:ℝ) := by
      simp only [pt,Prod.dist_eq,Real.dist_eq]
      dsimp [gap] at close
      exact_mod_cast close
    exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨bg,(dist_triangle p (pt a) (pt b)).trans
      (by linarith [show dist p (pt a) ≤ (e:ℝ) from pa])⟩⟩
  apply (measure_mono inc).trans
  apply (measure_biUnion_finset_le _ _).trans
  simp only [square_area _ _ positive,Finset.sum_const,nsmul_eq_mul]
  rw [show (G.card:ENNReal)=ENNReal.ofReal (G.card:ℝ) by simp,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply le_of_eq
  congr 1
  push_cast
  ring

end TrianglePacking

theorem OMA.solution : OMA.R_mo_218508_R1_H1_R1_H1_R1.H3 := TrianglePacking.packing
