import OMAReductions.R_mo_218508_R1_H1_R1_H1_R1

open OMA.R_mo_218508_R1_H1_R1_H1_R1

abbrev Pt := ℚ × ℚ
abbrev Bits := Bool × Bool
def determinant (a b c : Pt) :=
  (b.1-a.1)*(c.2-a.2)-(c.1-a.1)*(b.2-a.2)
def vertex (e : ℚ) (a : Pt) (s : Bits) : Pt :=
  (a.1+(if s.1 then e else -e),a.2+(if s.2 then e else -e))

theorem OMA.solution : OMA.R_mo_218508_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_mo_218508_R1_H1_R1_H1_R1.H2
  dsimp only
  intro a b c e _he near
  change |determinant a b c-2| ≤ _ at near
  change ∃ i k I K : Bits, determinant (vertex e a i) (vertex e b i) (vertex e c k) ≤ 2 ∧ 2 ≤ determinant (vertex e a I) (vertex e b I) (vertex e c K)
  obtain ⟨lo,hi⟩ := abs_le.mp near
  by_cases hx : 0 ≤ b.1-a.1 <;> by_cases hy : 0 ≤ b.2-a.2
  · rw [abs_of_nonneg hx,abs_of_nonneg hy] at lo hi
    refine ⟨(false,true),(true,false),(true,false),(false,true),?_,?_⟩
    all_goals simp only [vertex,Bool.false_eq_true,if_false,if_true]
    all_goals unfold determinant at *;dsimp at *;nlinarith
  · rw [abs_of_nonneg hx,abs_of_neg (lt_of_not_ge hy)] at lo hi
    refine ⟨(true,true),(false,false),(false,false),(true,true),?_,?_⟩
    all_goals simp only [vertex,Bool.false_eq_true,if_false,if_true]
    all_goals unfold determinant at *;dsimp at *;nlinarith
  · rw [abs_of_neg (lt_of_not_ge hx),abs_of_nonneg hy] at lo hi
    refine ⟨(false,false),(true,true),(true,true),(false,false),?_,?_⟩
    all_goals simp only [vertex,Bool.false_eq_true,if_false,if_true]
    all_goals unfold determinant at *;dsimp at *;nlinarith
  · rw [abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy)] at lo hi
    refine ⟨(true,false),(false,true),(false,true),(true,false),?_,?_⟩
    all_goals simp only [vertex,Bool.false_eq_true,if_false,if_true]
    all_goals unfold determinant at *;dsimp at *;nlinarith
