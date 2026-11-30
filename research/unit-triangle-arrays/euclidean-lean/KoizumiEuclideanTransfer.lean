import KoizumiCellTransfer

namespace KoizumiEuclideanTransfer
open KoizumiCellTransfer KoizumiCornerBounds KoizumiOpenSquares MeasureTheory

def distanceSq (a b : Site) := (a.1-b.1)^2+(a.2-b.2)^2
def diameterSq (a b c : Site) := max (distanceSq a b) (max (distanceSq b c) (distanceSq c a))

private theorem spanSq (x y z s : ℤ) (h₁ : (x-y)^2 ≤ s) (h₂ : (y-z)^2 ≤ s)
    (h₃ : (z-x)^2 ≤ s) : (span x y z)^2 ≤ s := by
  unfold span
  simp only [max_def,min_def]
  split_ifs <;> nlinarith [sq_nonneg (x-y)]

theorem width_sq (a b c : Site) : (widthSum a b c)^2 ≤ 4*diameterSq a b c := by
  let d := diameterSq a b c
  have h₁ : distanceSq a b≤d := le_max_left .. 
  have h₂ : distanceSq b c≤d := (le_max_left ..).trans (le_max_right ..)
  have h₃ : distanceSq c a≤d := (le_max_right ..).trans (le_max_right ..)
  have sub (i j : Site) (h : distanceSq i j≤d) :
      (i.1-j.1)^2≤d ∧ (i.2-j.2)^2≤d := by
    unfold distanceSq at h
    constructor <;> nlinarith [sq_nonneg (i.1-j.1),sq_nonneg (i.2-j.2)]
  have hx := spanSq a.1 b.1 c.1 d (sub _ _ h₁).1 (sub _ _ h₂).1 (sub _ _ h₃).1
  have hy := spanSq a.2 b.2 c.2 d (sub _ _ h₁).2 (sub _ _ h₂).2 (sub _ _ h₃).2
  change (span a.1 b.1 c.1 + span a.2 b.2 c.2)^2 ≤ 4*d
  nlinarith [sq_nonneg (span a.1 b.1 c.1-span a.2 b.2 c.2)]

theorem euclidean_to_axis (a b c : Site) (T : ℤ) (hT : 0≤T)
    (gap : 4*diameterSq a b c < (|det a b c|-T)^2) :
    widthSum a b c < |det a b c-T| := by
  have hs := (width_sq a b c).trans_lt gap
  have h : (|det a b c|-T)^2 ≤ (det a b c-T)^2 := by
    rcases le_or_gt 0 (det a b c) with ha|ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_neg ha];nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.le hT]
  by_contra! hn
  have hsq := mul_self_le_mul_self (abs_nonneg (det a b c-T)) hn
  rw [← sq,← sq,sq_abs] at hsq
  linarith

theorem koizumi_transfer (F : Finset Site) (N : ℕ) (hN : 0<N)
    (avoid : ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*diameterSq a b c < (|det a b c|-2*(N:ℤ))^2) :
    ∃ U : Set Pt, IsOpen U ∧ volume U = ENNReal.ofReal ((F.card:ℝ)/N) ∧
      ∀ p∈U, ∀ q∈U, ∀ r∈U, |area2 p q r|/2 ≠ 1 := by
  apply scaled_witness F N hN
  intro a ha b hb c hc
  exact euclidean_to_axis a b c _ (by positivity) (avoid a ha b hb c hc)

end KoizumiEuclideanTransfer
