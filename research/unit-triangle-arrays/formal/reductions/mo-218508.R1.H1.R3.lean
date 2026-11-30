import OMAReductions.R_mo_218508_R1

/- Koizumi's Euclidean lattice model suffices on any unbounded set of scales.
Every scale here ranges over a finite, explicit square of integer sites. -/
namespace OMA.R_mo_218508_R1_H1_R3
open Set MeasureTheory Metric Filter OMA.S_mo_218508

def H1 : Prop :=
  let d (a b c : ℤ × ℤ) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
  let ds (a b : ℤ × ℤ) := (a.1-b.1)^2+(a.2-b.2)^2
  let valid (N : ℕ) (F : Finset (ℤ × ℤ)) := ∀ a∈F, ∀ b∈F, ∀ c∈F,
    4*max (ds a b) (max (ds b c) (ds c a)) < (|d a b c|-2*(N:ℤ))^2
  let box (N : ℕ) (F : Finset (ℤ × ℤ)) := ∀ a∈F, |a.1|≤(N:ℤ) ∧ |a.2|≤(N:ℤ)
  ∃ B : ℕ, ∀ k : ℕ, ∃ N : ℕ, k≤N ∧ ∀ F : Finset (ℤ × ℤ),
    box N F → valid N F → F.card≤B*N

def H2 : Prop :=
  let d (a b c : ℤ × ℤ) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
  let ds (a b : ℤ × ℤ) := (a.1-b.1)^2+(a.2-b.2)^2
  let valid (N : ℕ) (F : Finset (ℤ × ℤ)) := ∀ a∈F, ∀ b∈F, ∀ c∈F,
    4*max (ds a b) (max (ds b c) (ds c a)) < (|d a b c|-2*(N:ℤ))^2
  let box (N : ℕ) (F : Finset (ℤ × ℤ)) := ∀ a∈F, |a.1|≤(N:ℤ) ∧ |a.2|≤(N:ℤ)
  ∀ K : Set (ℝ × ℝ), IsCompact K →
    (∀ p∈K, ∀ q∈K, ∀ r∈K, |cross p q r|/2≠1) →
    ∀ᶠ N : ℕ in atTop, ∃ F : Finset (ℤ × ℤ), box N F ∧ valid N F ∧
      volume K ≤ ENNReal.ofReal ((F.card:ℝ)/N)

theorem main : H1 → H2 → OMA.R_mo_218508_R1.H1 := by
  rintro ⟨B,good⟩ sample
  refine ⟨(B:ℝ)+1,by positivity,?_⟩
  intro G e he U large
  by_contra! free
  have compactU : IsCompact U := G.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_closedBall ..)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (sample U compactU free)
  obtain ⟨N,hN,bound⟩ := good (max k 1)
  have hNk : k≤N := (le_max_left ..).trans hN
  have hp : 0<N := lt_of_lt_of_le (by decide : 0<1) ((le_max_right ..).trans hN)
  obtain ⟨F,window,ok,area⟩ := hk N hNk
  have lim := bound F window ok
  have hn : 0<(N:ℝ) := by exact_mod_cast hp
  have card : (F.card:ℝ)/N ≤ B := (div_le_iff₀ hn).mpr (by exact_mod_cast lim)
  exact (not_lt_of_ge (area.trans (ENNReal.ofReal_le_ofReal (show (F.card:ℝ)/N ≤ (B:ℝ)+1 by linarith)))) large

end OMA.R_mo_218508_R1_H1_R3
