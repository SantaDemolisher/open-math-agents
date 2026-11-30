import OMAReductions.R_mo_218508_R1_H1_R1

/- Translating two base vertices to the same corner of their squares keeps the
base vector fixed. Moving the apex to the opposite corner changes the signed
determinant by twice the radius times the Manhattan base length. -/
namespace OMA.R_mo_218508_R1_H1_R1_H1_R1

open Metric Set MeasureTheory

def H1 : Prop :=
  let determinant (a b c : ℚ × ℚ) := (b.1-a.1)*(c.2-a.2)-(c.1-a.1)*(b.2-a.2)
  let gap (a b : ℚ × ℚ) := max |a.1-b.1| |a.2-b.2|
  ∃ K : ℚ, 0<K ∧ ∀ (F : Finset (ℚ × ℚ)) (e : ℚ), 0<e →
    (∀ a ∈ F, ∀ b ∈ F, a≠b → e < gap a b) →
    (∀ a ∈ F, ∀ b ∈ F, e*(|b.1-a.1|+|b.2-a.2|+2*e)<1) →
    K < (F.card:ℚ)*e^2 →
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F,
      |determinant a b c-2| ≤ 2*e*(|b.1-a.1|+|b.2-a.2|)

def H2 : Prop :=
  let determinant (a b c : ℚ × ℚ) := (b.1-a.1)*(c.2-a.2)-(c.1-a.1)*(b.2-a.2)
  let vertex (e : ℚ) (a : ℚ × ℚ) (s : Bool × Bool) : ℚ × ℚ :=
    (a.1+(if s.1 then e else -e),a.2+(if s.2 then e else -e))
  ∀ (a b c : ℚ × ℚ) (e : ℚ), 0<e →
    |determinant a b c-2| ≤ 2*e*(|b.1-a.1|+|b.2-a.2|) →
    ∃ i k I K : Bool × Bool,
      determinant (vertex e a i) (vertex e b i) (vertex e c k) ≤ 2 ∧
      2 ≤ determinant (vertex e a I) (vertex e b I) (vertex e c K)

def H3 : Prop :=
  let gap (a b : ℚ × ℚ) := max |a.1-b.1| |a.2-b.2|
  ∀ (F : Finset (ℚ × ℚ)) (e : ℚ), 0<e →
    ∃ G : Finset (ℚ × ℚ), G ⊆ F ∧ (∀ a ∈ G, ∀ b ∈ G, a≠b → e < gap a b) ∧
      volume (⋃ a ∈ F, closedBall ((a.1:ℝ),(a.2:ℝ)) (e:ℝ)) ≤
        ENNReal.ofReal ((16*(G.card:ℚ)*e^2 : ℚ):ℝ)

theorem main : H1 → H2 → H3 → OMA.R_mo_218508_R1_H1_R1.H1 := by
  rintro ⟨K,pos,approx⟩ bridge pack
  refine ⟨((16*K:ℚ):ℝ),by positivity,?_⟩
  intro F e he
  dsimp only
  intro near big
  obtain ⟨G,sub,sep,bound⟩ := pack F e he
  have bound' := big.trans_le bound
  have casted : ((16*K:ℚ):ℝ) < ((16*(G.card:ℚ)*e^2:ℚ):ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff'.mp bound').1
  have rat : 16*K < 16*(G.card:ℚ)*e^2 := by exact_mod_cast casted
  have enough : K < (G.card:ℚ)*e^2 := by linarith
  obtain ⟨a,ha,b,hb,c,hc,h⟩ := approx G e he sep
    (fun a ha b hb => near a (sub ha) b (sub hb)) enough
  obtain ⟨i,k,I,J,lo,hi⟩ := bridge a b c e he h
  exact ⟨a,sub ha,b,sub hb,c,sub hc,i,i,k,I,I,J,lo,hi⟩

end OMA.R_mo_218508_R1_H1_R1_H1_R1
