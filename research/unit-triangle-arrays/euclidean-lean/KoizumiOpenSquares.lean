import KoizumiCornerBounds

namespace KoizumiOpenSquares
open KoizumiCornerBounds
abbrev Pt := ℝ × ℝ

def area2 (a b c : Pt) : ℝ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def box (a : Site) (u : Pt) : Pt := ((a.1:ℝ)+u.1,(a.2:ℝ)+u.2)
def off (e : Bits) : Pt := ((e.1.val:ℝ),(e.2.val:ℝ))
noncomputable def mid : Pt := (1/2,1/2)
def inside (u : Pt) := 0<u.1 ∧ u.1<1 ∧ 0<u.2 ∧ u.2<1
def blend (t a b : ℝ) := (1-t)*a+t*b
def square (u : Pt) (f : Bits → ℝ) := blend u.1
  (blend u.2 (f (0,0)) (f (0,1))) (blend u.2 (f (1,0)) (f (1,1)))

private theorem blend_le {t a b T : ℝ} (ht : 0≤t) (ht' : t≤1) (ha : a≤T) (hb : b≤T) :
    blend t a b≤T := by
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hb ht]

private theorem blend_rigid {t a b T : ℝ} (ht : 0<t) (ht' : t<1) (ha : a≤T) (hb : b≤T)
    (eq : blend t a b=T) : a=T ∧ b=T := by
  unfold blend at eq
  have h := mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr ha)
  have h' := mul_nonneg ht.le (sub_nonneg.mpr hb)
  constructor
  · by_contra! hne
    have hp := mul_pos (sub_pos.mpr ht') (sub_pos.mpr (lt_of_le_of_ne ha hne))
    linarith only [eq,hp,h']
  · by_contra! hne
    have hp := mul_pos ht (sub_pos.mpr (lt_of_le_of_ne hb hne))
    linarith only [eq,hp,h]

private theorem square_le {u : Pt} (hu : inside u) {f : Bits → ℝ} {T : ℝ}
    (h : ∀ e, f e≤T) : square u f≤T := by
  exact blend_le hu.1.le hu.2.1.le (blend_le hu.2.2.1.le hu.2.2.2.le (h _) (h _))
    (blend_le hu.2.2.1.le hu.2.2.2.le (h _) (h _))

private theorem square_rigid {u : Pt} (hu : inside u) {f : Bits → ℝ} {T : ℝ}
    (h : ∀ e, f e≤T) (eq : square u f=T) : ∀ e, f e=T := by
  obtain ⟨ha,hb⟩ := blend_rigid hu.1 hu.2.1
    (blend_le hu.2.2.1.le hu.2.2.2.le (h _) (h _))
    (blend_le hu.2.2.1.le hu.2.2.2.le (h _) (h _)) eq
  obtain ⟨h00,h01⟩ := blend_rigid hu.2.2.1 hu.2.2.2 (h _) (h _) ha
  obtain ⟨h10,h11⟩ := blend_rigid hu.2.2.1 hu.2.2.2 (h _) (h _) hb
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> assumption

private theorem eval₁ (a : Site) (u b c : Pt) :
    area2 (box a u) b c = square u (fun e => area2 (box a (off e)) b c) := by
  norm_num [area2,box,off,square,blend];ring

private theorem eval₂ (a : Pt) (b : Site) (u c : Pt) :
    area2 a (box b u) c = square u (fun e => area2 a (box b (off e)) c) := by
  norm_num [area2,box,off,square,blend];ring

private theorem eval₃ (a b : Pt) (c : Site) (u : Pt) :
    area2 a b (box c u) = square u (fun e => area2 a b (box c (off e))) := by
  norm_num [area2,box,off,square,blend];ring

private theorem corner (a b c : Site) (e f g : Bits) :
    area2 (box a (off e)) (box b (off f)) (box c (off g)) =
      (det (a+site e) (b+site f) (c+site g) : ℝ) := by
  simp [area2,det,box,off,site]

private theorem center (a b c : Site) :
    area2 (box a mid) (box b mid) (box c mid)=(det a b c:ℝ) := by
  simp [area2,box,mid,det]

theorem open_low (a b c : Site) (u v w : Pt) (hu : inside u) (hv : inside v)
    (hw : inside w) (T : ℤ) (gap : det a b c + widthSum a b c < T) :
    area2 (box a u) (box b v) (box c w) < T := by
  let F := fun e f g : Bits => area2 (box a (off e)) (box b (off f)) (box c (off g))
  have le₀ (e f g : Bits) : F e f g ≤ (T:ℝ) := by
    dsimp [F];rw [corner];exact_mod_cast (corner_side a b c e f g T).1 gap
  have le₁ (e f : Bits) : area2 (box a (off e)) (box b (off f)) (box c w) ≤ T := by
    rw [eval₃];exact square_le hw (le₀ e f)
  have le₂ (e : Bits) : area2 (box a (off e)) (box b v) (box c w) ≤ T := by
    rw [eval₂];exact square_le hv (le₁ e)
  have le₃ : area2 (box a u) (box b v) (box c w) ≤ T := by
    rw [eval₁];exact square_le hu le₂
  refine lt_of_le_of_ne le₃ ?_
  intro heq
  rw [eval₁] at heq
  have e₂ := square_rigid hu le₂ heq
  have e₁ (e : Bits) := square_rigid hv (le₁ e) ((eval₂ _ _ _ _).symm.trans (e₂ e))
  have e₀ (e f : Bits) := square_rigid hw (le₀ e f) ((eval₃ _ _ _ _).symm.trans (e₁ e f))
  have hmid (e f : Bits) : area2 (box a (off e)) (box b (off f)) (box c mid) = T := by
    rw [eval₃];change square mid (F e f)=_;simp [square,e₀,blend,mid];ring
  have hmid₂ (e : Bits) : area2 (box a (off e)) (box b mid) (box c mid) = T := by
    rw [eval₂];simp only [square,hmid]; dsimp [blend,mid];ring
  have hmid₃ : area2 (box a mid) (box b mid) (box c mid) = T := by
    rw [eval₁];simp only [square,hmid₂];dsimp [blend,mid];ring
  rw [center] at hmid₃
  have hs (x y z : ℤ) : 0 ≤ span x y z := by unfold span;omega
  have hn : 0≤widthSum a b c := add_nonneg (hs ..) (hs ..)
  have hlt : det a b c<T := by omega
  exact (ne_of_lt (show (det a b c:ℝ)<T by exact_mod_cast hlt)) hmid₃

theorem open_high (a b c : Site) (u v w : Pt) (hu : inside u) (hv : inside v)
    (hw : inside w) (T : ℤ) (gap : T < det a b c - widthSum a b c) :
    (T:ℝ) < area2 (box a u) (box b v) (box c w) := by
  have ds : det b a c = -det a b c := by unfold det;ring
  have ws : widthSum b a c = widthSum a b c := by
    simp [widthSum,span,max_left_comm,min_left_comm]
  have lo := open_low b a c v u w hv hu hw (-T) (by rw [ds,ws];omega)
  have swap (A B C : Pt) : area2 B A C = -area2 A B C := by unfold area2;ring
  rw [swap,Int.cast_neg] at lo
  linarith

theorem open_avoids (a b c : Site) (u v w : Pt) (hu : inside u) (hv : inside v)
    (hw : inside w) (T : ℤ) (gap : widthSum a b c < |det a b c-T|) :
    area2 (box a u) (box b v) (box c w) ≠ T := by
  rcases lt_abs.mp gap with h|h
  · exact ne_of_gt (open_high a b c u v w hu hv hw T (by omega))
  · exact ne_of_lt (open_low a b c u v w hu hv hw T (by omega))

end KoizumiOpenSquares
