import OMAReductions.R_mo_218508_R1_H1_R1

open Metric Set OMA.S_mo_218508

namespace TriangleCornerBridge

abbrev Pt := ℚ × ℚ
abbrev Plane := ℝ × ℝ
abbrev Bits := Bool × Bool
def pt (a : Pt) : Plane := ((a.1:ℝ),(a.2:ℝ))
def vertex (e : ℚ) (a : Pt) (s : Bits) : Pt :=
  (a.1 + (if s.1 then e else -e), a.2 + (if s.2 then e else -e))
def D (e : ℚ) (a b c : Pt) (i j k : Bits) :=
  let p := vertex e a i
  let q := vertex e b j
  let r := vertex e c k
  (q.1-p.1)*(r.2-p.2) - (r.1-p.1)*(q.2-p.2)

theorem vertex_mem (e : ℚ) (he : 0 < e) (a : Pt) (s : Bits) :
    pt (vertex e a s) ∈ closedBall (pt a) (e:ℝ) := by
  obtain ⟨i,j⟩ := s
  have pos : (0:ℝ)<e := by exact_mod_cast he
  rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  cases i <;> cases j <;> simp [vertex,pt,abs_of_pos pos]

theorem cast_D (e : ℚ) (a b c : Pt) (i j k : Bits) :
    cross (pt (vertex e a i)) (pt (vertex e b j)) (pt (vertex e c k)) =
    (D e a b c i j k : ℝ) := by simp [cross,pt,D]

end TriangleCornerBridge

open TriangleCornerBridge

theorem OMA.solution : OMA.R_mo_218508_R1_H1_R1.H2 := by
  intro a b c e he
  change (∃ i j k I J K : Bits, D e a b c i j k ≤ 2 ∧ 2 ≤ D e a b c I J K) →
    ∃ p ∈ closedBall (pt a) (e:ℝ), ∃ q ∈ closedBall (pt b) (e:ℝ),
      ∃ r ∈ closedBall (pt c) (e:ℝ), |cross p q r| / 2 = 1
  rintro ⟨i,j,k,I,J,K,hlo,hhi⟩
  change D e a b c i j k ≤ 2 at hlo
  change 2 ≤ D e a b c I J K at hhi
  let T := closedBall (pt a) (e:ℝ) ×ˢ (closedBall (pt b) (e:ℝ) ×ˢ closedBall (pt c) (e:ℝ))
  let g : Plane × Plane × Plane → ℝ := fun t => cross t.1 t.2.1 t.2.2
  let v (s t u : Bits) := (pt (vertex e a s),pt (vertex e b t),pt (vertex e c u))
  have mem (s t u : Bits) : v s t u ∈ T :=
    ⟨vertex_mem _ he _ _,vertex_mem _ he _ _,vertex_mem _ he _ _⟩
  have conn (z : Pt) : IsPreconnected (closedBall (pt z) (e:ℝ)) :=
    (convex_closedBall (pt z) (e:ℝ)).isPreconnected
  have connected : IsPreconnected T := (conn a).prod ((conn b).prod (conn c))
  have cont : Continuous g := by unfold g cross; fun_prop
  have eqv (s t u : Bits) : g (v s t u) = (D e a b c s t u : ℝ) := cast_D _ _ _ _ _ _ _
  have lo : g (v i j k) ≤ 2 := by rw [eqv]; exact_mod_cast hlo
  have hi : 2 ≤ g (v I J K) := by rw [eqv]; exact_mod_cast hhi
  obtain ⟨w,hw,hw'⟩ := connected.intermediate_value (mem i j k) (mem I J K) cont.continuousOn ⟨lo,hi⟩
  refine ⟨w.1,hw.1,w.2.1,hw.2.1,w.2.2,hw.2.2,?_⟩
  change cross w.1 w.2.1 w.2.2 = 2 at hw'
  rw [hw']
  norm_num
