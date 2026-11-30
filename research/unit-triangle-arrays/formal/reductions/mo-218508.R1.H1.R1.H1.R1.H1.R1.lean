import OMAReductions.R_mo_218508_R1_H1_R1_H1_R1

/- Scaling by 4/e and rounding each coordinate to its floor replaces the
rational centers by distinct lattice points. The target is the integer floor
of 32/e². Only a linear cardinality threshold and a single integer
determinant inequality remain. -/
namespace OMA.R_mo_218508_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ B : ℕ, 0<B ∧ ∀ N : ℤ, 0<N → ∀ P : Finset (ℤ × ℤ), (B:ℤ)*N < P.card →
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
      |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)-N| ≤ |b.1-a.1|+|b.2-a.2|

def H2 : Prop :=
  ∀ B : ℕ, 0<B → ∀ (F : Finset (ℚ × ℚ)) (e : ℚ), 0<e →
    (∀ a∈F, ∀ b∈F, a≠b → e < max |b.1-a.1| |b.2-a.2|) →
    (∀ a∈F, ∀ b∈F, e*(|b.1-a.1|+|b.2-a.2|+2*e)<1) →
    32*(B:ℚ)<(F.card:ℚ)*e^2 →
    ∃ (N : ℤ) (P : Finset (ℤ × ℤ)), 0<N ∧ (B:ℤ)*N < P.card ∧
    ((∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
      |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)-N| ≤ |b.1-a.1|+|b.2-a.2|) →
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F,
      |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)-2| ≤ 2*e*(|b.1-a.1|+|b.2-a.2|))

theorem main : H1 → H2 → OMA.R_mo_218508_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨B,hB,lattice⟩ discretize
  unfold OMA.R_mo_218508_R1_H1_R1_H1_R1.H1
  dsimp only
  refine ⟨32*(B:ℚ),by positivity,?_⟩
  intro F e he sep near enough
  have sep' : ∀ a∈F, ∀ b∈F, a≠b → e < max |b.1-a.1| |b.2-a.2| := by
    intro a ha b hb ne
    simpa only [abs_sub_comm a.1 b.1,abs_sub_comm a.2 b.2] using sep a ha b hb ne
  obtain ⟨N,P,hN,card,lift⟩ := discretize B hB F e he sep' near enough
  obtain ⟨a,ha,b,hb,c,hc,h⟩ := lift (lattice N hN P card)
  exact ⟨a,ha,b,hb,c,hc,by simpa only [mul_comm (b.2-a.2) (c.1-a.1)] using h⟩

end OMA.R_mo_218508_R1_H1_R1_H1_R1_H1_R1
