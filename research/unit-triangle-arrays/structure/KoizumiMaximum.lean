import KoizumiLimit
import KoizumiNormalize

namespace KoizumiMaximum
open Set KoizumiCornerBounds KoizumiEuclideanTransfer KoizumiLimit

private noncomputable def window (N : ℕ) : Finset Site :=
  Finset.Icc (-(N:ℤ)) (N:ℤ) ×ˢ Finset.Icc (-(N:ℤ)) (N:ℤ)

private theorem card_le_window (N : ℕ) {F : Finset Site} (ok : valid N F) :
    F.card≤(window N).card := by
  classical
  obtain ⟨G,card,inside,_⟩ := KoizumiNormalize.normalize F N ok
  rw [←card]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hx,hy⟩ := inside a ha
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hx),Finset.mem_Icc.mpr (abs_le.mp hy)⟩

theorem exists_maximum (N : ℕ) :
    ∃ W : Finset Site, valid N W ∧ ∀ F : Finset Site, valid N F → F.card≤W.card := by
  classical
  let S := (Finset.range ((window N).card+1)).filter
    (fun k => ∃ F : Finset Site, valid N F ∧ F.card=k)
  have empty : valid N ∅ := by simp [valid]
  have zero : 0∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),∅,empty,rfl⟩
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image id ⟨0,zero⟩
  obtain ⟨_,W,ok,card⟩ := Finset.mem_filter.mp hk
  refine ⟨W,ok,?_⟩
  intro F hF
  rw [card]
  apply hmax F.card
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (card_le_window N hF)),
    F,hF,rfl⟩

theorem attained (N : ℕ) :
    ∃ W : Finset Site, valid N W ∧ ratio N = ENNReal.ofReal ((W.card:ℝ)/N) := by
  obtain ⟨W,hW,upper⟩ := exists_maximum N
  refine ⟨W,hW,le_antisymm ?_ ?_⟩
  · apply iSup_le;intro F
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (by exact_mod_cast upper F.val F.property) (Nat.cast_nonneg N)
  · exact le_iSup (fun F : {F : Finset Site // valid N F} =>
      ENNReal.ofReal ((F.val.card:ℝ)/N)) ⟨W,hW⟩

end KoizumiMaximum
