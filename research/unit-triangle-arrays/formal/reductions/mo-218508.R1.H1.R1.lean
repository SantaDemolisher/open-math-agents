import OMAReductions.R_mo_218508_R1

/- For an ordered triple of squares, its determinant covers +2 exactly when
some corner values bracket +2. Reversing two vertices accounts for sign.
Squares at a large taxicab separation already contain an explicit unit
triangle. H1 asks for the remaining uniform bound on finite rational corner
data under the diameter restriction. -/
namespace OMA.R_mo_218508_R1_H1_R1

open Metric Set MeasureTheory OMA.S_mo_218508

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset (ℚ × ℚ)) (e : ℚ), 0 < e →
  let pt (a : ℚ × ℚ) : ℝ × ℝ := ((a.1:ℝ),(a.2:ℝ))
  let vertex (a : ℚ × ℚ) (s : Bool × Bool) : ℚ × ℚ :=
    (a.1 + (if s.1 then e else -e), a.2 + (if s.2 then e else -e))
  let D (a b c : ℚ × ℚ) (i j k : Bool × Bool) :=
    let p := vertex a i
    let q := vertex b j
    let r := vertex c k
    (q.1-p.1)*(r.2-p.2) - (r.1-p.1)*(q.2-p.2)
  (∀ a ∈ F, ∀ b ∈ F, e * (|b.1-a.1|+|b.2-a.2|+2*e) < 1) →
  ENNReal.ofReal C < volume (⋃ a ∈ F, closedBall (pt a) (e:ℝ)) →
  ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, ∃ i j k I J K : Bool × Bool,
      D a b c i j k ≤ 2 ∧ 2 ≤ D a b c I J K

def H2 : Prop :=
  ∀ (a b c : ℚ × ℚ) (e : ℚ), 0 < e →
  let pt (a : ℚ × ℚ) : ℝ × ℝ := ((a.1:ℝ),(a.2:ℝ))
  let vertex (a : ℚ × ℚ) (s : Bool × Bool) : ℚ × ℚ :=
    (a.1 + (if s.1 then e else -e), a.2 + (if s.2 then e else -e))
  let D (a b c : ℚ × ℚ) (i j k : Bool × Bool) :=
    let p := vertex a i
    let q := vertex b j
    let r := vertex c k
    (q.1-p.1)*(r.2-p.2) - (r.1-p.1)*(q.2-p.2)
  (∃ i j k I J K : Bool × Bool,
      D a b c i j k ≤ 2 ∧ 2 ≤ D a b c I J K) →
  ∃ p ∈ closedBall (pt a) (e:ℝ), ∃ q ∈ closedBall (pt b) (e:ℝ),
    ∃ r ∈ closedBall (pt c) (e:ℝ), |cross p q r| / 2 = 1

def H3 : Prop :=
  ∀ (a b : ℝ × ℝ) (e : ℝ), 0 < e →
  1 ≤ e * (|b.1-a.1|+|b.2-a.2|+2*e) →
  ∃ p ∈ closedBall a e, ∃ q ∈ closedBall a e, ∃ r ∈ closedBall b e,
    |cross p q r| / 2 = 1

theorem main : H1 → H2 → H3 → OMA.R_mo_218508_R1.H1 := by
  rintro ⟨C,pos,tiny⟩ bridge far
  refine ⟨C,pos,?_⟩
  intro F e he
  let pt (a : ℚ × ℚ) : ℝ × ℝ := ((a.1:ℝ),(a.2:ℝ))
  let U := ⋃ a ∈ F, closedBall (pt a) (e:ℝ)
  change ENNReal.ofReal C < volume U → ∃ p ∈ U, ∃ q ∈ U, ∃ r ∈ U, |cross p q r| / 2 = 1
  intro large
  have mem {a : ℚ × ℚ} (ha : a ∈ F) {p : ℝ × ℝ} (hp : p ∈ closedBall (pt a) (e:ℝ)) : p ∈ U :=
    mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,hp⟩⟩
  by_cases near : ∀ a ∈ F, ∀ b ∈ F, e*(|b.1-a.1|+|b.2-a.2|+2*e) < 1
  · obtain ⟨a,ha,b,hb,c,hc,w⟩ := tiny F e he near large
    obtain ⟨p,hp,q,hq,r,hr,one⟩ := bridge a b c e he w
    exact ⟨p,mem ha hp,q,mem hb hq,r,mem hc hr,one⟩
  · push Not at near
    obtain ⟨a,ha,b,hb,hab⟩ := near
    obtain ⟨p,hp,q,hq,r,hr,one⟩ := far (pt a) (pt b) (e:ℝ) (by exact_mod_cast he)
      (by dsimp [pt]; exact_mod_cast hab)
    exact ⟨p,mem ha hp,q,mem ha hq,r,mem hb hr,one⟩

end OMA.R_mo_218508_R1_H1_R1
