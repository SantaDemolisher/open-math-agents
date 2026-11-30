import OMAReductions.R_mo_514729_R2

-- Credit: @SantaDemolisher
namespace OMA.R_mo_514729_R2_H2_R1
open OMA.S_mo_514729
open scoped BigOperators

/-- Preserve the partition into equal subset sums with bounded positive weights. -/
def H1 : Prop :=
  let value (a : ℕ → ℕ) (s : Finset ℕ) := ∑ i ∈ s, (if i=0 then 1 else a i-a (i-1))
  ∀ (a : ℕ → ℕ), StrictMono a → a 0=2 → ∀ n : ℕ,
    ∃ b : ℕ → ℕ, StrictMono b ∧ b 0=2 ∧ b n ≤ 2+3*n*n.factorial ∧
      ∀ s∈(Finset.range (n+1)).powerset, ∀ t∈(Finset.range (n+1)).powerset,
        value a s=value a t ↔ value b s=value b t

/-- Equal subset-sum fibers preserve every additive statistic of the nonzero bins. -/
def H2 : Prop :=
  let value (a : ℕ → ℕ) (s : Finset ℕ) := ∑ i ∈ s, (if i=0 then 1 else a i-a (i-1))
  ∀ (a b : ℕ → ℕ), Monotone a → Monotone b → a 0=2 → b 0=2 → ∀ n : ℕ,
    (∀ s∈(Finset.range (n+1)).powerset, ∀ t∈(Finset.range (n+1)).powerset,
        value a s=value a t ↔ value b s=value b t) →
    ∀ (p : ℝ) (f : ℝ → ℝ), f 0=0 →
      (∑ i ∈ Finset.range (a n), f (mass a p n i)) =
       ∑ j ∈ Finset.range (b n), f (mass b p n j)

theorem main : H1 → H2 → OMA.R_mo_514729_R2.H2 := by
  intro compress fibers a inc a0 n
  obtain ⟨b,bi,b0,bound,same⟩ := compress a inc a0 n
  exact ⟨b,bi,b0,bound,fibers a b inc.monotone bi.monotone a0 b0 n same⟩

end OMA.R_mo_514729_R2_H2_R1
