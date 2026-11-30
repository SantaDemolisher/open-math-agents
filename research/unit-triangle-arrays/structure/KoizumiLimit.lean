import KoizumiConverse

namespace KoizumiLimit
open Set Filter MeasureTheory KoizumiCornerBounds KoizumiOpenSquares
open KoizumiEuclideanTransfer KoizumiConverse
open scoped Topology

def avoids (U : Set Pt) := ∀ p∈U, ∀ q∈U, ∀ r∈U, |area2 p q r|/2 ≠ 1
def valid (N : ℕ) (F : Finset Site) :=
  ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*diameterSq a b c < (|det a b c|-2*(N:ℤ))^2

noncomputable def continuum : ENNReal :=
  ⨆ U : {U : Set Pt // MeasurableSet U ∧ avoids U}, volume U.val

noncomputable def ratio (N : ℕ) : ENNReal :=
  ⨆ F : {F : Finset Site // valid N F}, ENNReal.ofReal ((F.val.card:ℝ)/N)

theorem finite_le_continuum {N : ℕ} (hn : 0<N) : ratio N≤continuum := by
  apply iSup_le
  intro F
  obtain ⟨U,op,vol,avoid⟩ := koizumi_transfer F.val N hn F.property
  rw [←vol]
  exact le_iSup (fun U : {U : Set Pt // MeasurableSet U ∧ avoids U} => volume U.val)
    ⟨U,op.measurableSet,avoid⟩

private theorem compact_le_eventually {K : Set Pt} (hk : IsCompact K) (avoid : avoids K) :
    ∀ᶠ N : ℕ in atTop, volume K ≤ ratio N := by
  obtain ⟨δ,hδ,sample⟩ := compact_sampling hk avoid
  have tend : Tendsto (fun N : ℕ => (Real.sqrt (N:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [(tendsto_order.mp tend).2 (δ/5) (by positivity),eventually_gt_atTop 0]
    with N small hN
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let h := (Real.sqrt (N:ℝ))⁻¹
  have hh : 0<h := by dsimp [h];positivity
  have sq : h^2=(N:ℝ)⁻¹ := by dsimp [h];rw [inv_pow,Real.sq_sqrt hn.le]
  obtain ⟨F,vol,hF⟩ := sample N h hh (by rw [sq,inv_mul_cancel₀ hn.ne']) (by dsimp [h];linarith)
  have simpvol : (F.card:ENNReal)*(ENNReal.ofReal h)^2 =
      ENNReal.ofReal ((F.card:ℝ)/N) := by
    rw [← ENNReal.ofReal_pow hh.le,sq]
    simp only [div_eq_mul_inv,ENNReal.ofReal_mul (Nat.cast_nonneg F.card),ENNReal.ofReal_natCast]
  rw [simpvol] at vol
  exact vol.trans (le_iSup (fun F : {F : Finset Site // valid N F} =>
    ENNReal.ofReal ((F.val.card:ℝ)/N)) ⟨F,hF⟩)

/-- Koizumi's extremal ratios converge to the measurable-set supremum, including
the possibility that the common limit is infinite. -/
theorem tendsto_ratio : Tendsto ratio atTop (𝓝 continuum) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨U,hU⟩ := lt_iSup_iff.mp hx
    obtain ⟨K,sub,hk,hvol⟩ := U.property.1.exists_lt_isCompact hU
    have avoid : avoids K := fun p hp q hq r hr => U.property.2 p (sub hp) q (sub hq) r (sub hr)
    filter_upwards [compact_le_eventually hk avoid] with N hN using hvol.trans_le hN
  · intro x hx
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN using (finite_le_continuum hN).trans_lt hx

end KoizumiLimit
