import Mathlib

namespace KoizumiCornerBounds

abbrev Site := ℤ × ℤ
abbrev Bits := Fin 2 × Fin 2

def site (p : Bits) : Site := (p.1.val,p.2.val)
def det (a b c : Site) : ℤ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def span (x y z : ℤ) := max x (max y z) - min x (min y z)
def widthSum (a b c : Site) := span a.1 b.1 c.1 + span a.2 b.2 c.2

private def lin (e f g : Fin 2) (x y z : ℤ) : ℤ :=
  (e.val:ℤ)*(y-z)+(f.val:ℤ)*(z-x)+(g.val:ℤ)*(x-y)

private theorem lin_range (e f g : Fin 2) (x y z : ℤ) :
    |lin e f g x y z| ≤ span x y z := by
  rw [abs_le]
  fin_cases e <;> fin_cases f <;> fin_cases g <;>
    norm_num [lin,span] <;> omega

private theorem square_range : ∀ e f g : Bits, |det (site e) (site f) (site g)| ≤ 1 := by
  decide

/-- Corner triangles have integral doubled areas. Their error in doubled area
is at most the sum of the two axis spans plus one. -/
theorem corner_bound (a b c : Site) (e f g : Bits) :
    |det (a+site e) (b+site f) (c+site g)-det a b c| ≤ widthSum a b c + 1 := by
  let X := lin e.1 f.1 g.1 a.2 b.2 c.2
  let Y := lin e.2 f.2 g.2 a.1 b.1 c.1
  let Z := det (site e) (site f) (site g)
  have eq : det (a+site e) (b+site f) (c+site g)-det a b c=X-Y+Z := by
    dsimp [det,site,X,Y,Z,lin];ring
  rw [eq]
  have hx : |X| ≤ span a.2 b.2 c.2 := lin_range .. 
  have hy : |Y| ≤ span a.1 b.1 c.1 := lin_range ..
  have hz : |Z| ≤ 1 := square_range ..
  unfold widthSum
  linarith only [abs_add_le (X-Y) Z,abs_sub X Y,hx,hy,hz]

/-- Slotwise corner rounding preserves either weak side of an integer
target under the exact axis-span gap on the original sites. -/
theorem corner_side (a b c : Site) (e f g : Bits) (T : ℤ) :
    (det a b c + widthSum a b c < T →
       det (a+site e) (b+site f) (c+site g) ≤ T) ∧
    (T < det a b c - widthSum a b c →
       T ≤ det (a+site e) (b+site f) (c+site g)) := by
  have h := (abs_le.mp (corner_bound a b c e f g))
  omega

end KoizumiCornerBounds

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

namespace KoizumiCellTransfer
open Set MeasureTheory KoizumiOpenSquares KoizumiCornerBounds

def tile (h : ℝ) (a : Site) : Set Pt :=
  Ioo (h*a.1) (h*((a.1:ℝ)+1)) ×ˢ Ioo (h*a.2) (h*((a.2:ℝ)+1))

def board (F : Finset Site) (h : ℝ) := ⋃ a ∈ F, tile h a

theorem open_board (F : Finset Site) (h : ℝ) : IsOpen (board F h) :=
  isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_Ioo.prod isOpen_Ioo))

private theorem same_index {h x : ℝ} (hp : 0<h) {i j : ℤ}
    (hi : x∈Ioo (h*i) (h*((i:ℝ)+1))) (hj : x∈Ioo (h*j) (h*((j:ℝ)+1))) : i=j := by
  have bound {a b : ℤ} (hab : a<b) : h*((a:ℝ)+1)≤h*b :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (show a+1≤b by omega)) hp.le
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim ((not_lt_of_ge (hi.2.le.trans (bound lt))) hj.1)
  · exact eq
  · exact False.elim ((not_lt_of_ge (hj.2.le.trans (bound gt))) hi.1)

theorem area_board (F : Finset Site) {h : ℝ} (hp : 0<h) :
    volume (board F h)=(F.card:ENNReal)*(ENNReal.ofReal h)^2 := by
  have dis : (↑F : Set Site).PairwiseDisjoint (tile h) := by
    intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro p h₁ h₂
    exact hab (Prod.ext (same_index hp h₁.1 h₂.1) (same_index hp h₁.2 h₂.2))
  have one (a : Site) : volume (tile h a)=(ENNReal.ofReal h)^2 := by
    rw [tile,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo]
    rw [show h*((a.1:ℝ)+1)-h*a.1=h by ring,show h*((a.2:ℝ)+1)-h*a.2=h by ring,sq]
  unfold board
  rw [measure_biUnion_finset dis (fun _ _ => measurableSet_Ioo.prod measurableSet_Ioo)]
  simp [one,nsmul_eq_mul]

private theorem represent {F : Finset Site} {h : ℝ} (hh : 0<h) {p : Pt} (hp : p∈board F h) :
    ∃ a∈F, ∃ u : Pt, inside u ∧ p=(h*(box a u).1,h*(box a u).2) := by
  obtain ⟨a,ha⟩ := mem_iUnion.mp hp
  obtain ⟨ha,hp⟩ := mem_iUnion.mp ha
  let u : Pt := (p.1/h-a.1,p.2/h-a.2)
  have one {x : ℝ} {i : ℤ} (hi : x∈Ioo (h*i) (h*((i:ℝ)+1))) :
      0<x/h-i ∧ x/h-i<1 := by
    constructor
    · apply sub_pos.mpr
      exact (lt_div_iff₀ hh).mpr (by linarith only [hi.1])
    · have := (div_lt_iff₀ hh).mpr (show x<((i:ℝ)+1)*h by linarith only [hi.2])
      linarith
  refine ⟨a,ha,u,⟨(one hp.1).1,(one hp.1).2,(one hp.2).1,(one hp.2).2⟩,?_⟩
  apply Prod.ext <;> dsimp [u,box] <;> field_simp <;> ring

theorem board_avoids {F : Finset Site} {h : ℝ} (hh : 0<h) (T : ℤ)
    (gap : ∀ a∈F, ∀ b∈F, ∀ c∈F, widthSum a b c < |det a b c-T|) :
    ∀ p∈board F h, ∀ q∈board F h, ∀ r∈board F h, area2 p q r ≠ h^2*T := by
  rintro p hp q hq r hr
  obtain ⟨a,ha,u,hu,rfl⟩ := represent hh hp
  obtain ⟨b,hb,v,hv,rfl⟩ := represent hh hq
  obtain ⟨c,hc,w,hw,rfl⟩ := represent hh hr
  have ne := open_avoids a b c u v w hu hv hw T (gap a ha b hb c hc)
  have sc (A B C : Pt) :
      area2 (h*A.1,h*A.2) (h*B.1,h*B.2) (h*C.1,h*C.2)=h^2*area2 A B C := by
    unfold area2;ring
  rw [sc]
  exact fun eq => ne (mul_left_cancel₀ (pow_ne_zero 2 hh.ne') eq)

/-- Every finite axis-span-avoiding lattice set gives an open measurable
unit-area-triangle avoider with measure exactly its cardinality divided by N. -/
theorem scaled_witness (F : Finset Site) (N : ℕ) (hN : 0<N)
    (gap : ∀ a∈F, ∀ b∈F, ∀ c∈F, widthSum a b c < |det a b c-2*(N:ℤ)|) :
    ∃ U : Set Pt, IsOpen U ∧ volume U = ENNReal.ofReal ((F.card:ℝ)/N) ∧
      ∀ p∈U, ∀ q∈U, ∀ r∈U, |area2 p q r|/2 ≠ 1 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let h := 1/Real.sqrt (N:ℝ)
  have hh : 0<h := by dsimp [h];positivity
  have hs : h^2 = 1/(N:ℝ) := by dsimp [h];rw [div_pow,one_pow,Real.sq_sqrt hn.le]
  refine ⟨board F h,open_board F h,?_,?_⟩
  · rw [area_board F hh,← ENNReal.ofReal_pow hh.le,hs]
    simp only [div_eq_mul_inv,one_mul,ENNReal.ofReal_mul (Nat.cast_nonneg F.card), ENNReal.ofReal_natCast]
  · intro p hp q hq r hr eq
    have detne := board_avoids hh (2*(N:ℤ)) gap
    have scale : h^2*((2*(N:ℤ):ℤ):ℝ)=2 := by rw [hs];push_cast;field_simp
    simp only [scale] at detne
    have val : |area2 p q r|=2 := by linarith
    rcases abs_choice (area2 p q r) with pos|neg
    · exact detne p hp q hq r hr (pos.symm.trans val)
    · have swap : area2 q p r = -area2 p q r := by unfold area2;ring
      exact detne q hq p hp r hr (by linarith)

end KoizumiCellTransfer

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

namespace KoizumiClosedGrid

open Set MeasureTheory

abbrev Cell := ℤ × ℤ
abbrev Plane := ℝ × ℝ

def tile (h : ℝ) (a : Cell) : Set Plane :=
  Icc (h*a.1) (h*(a.1+1)) ×ˢ Icc (h*a.2) (h*(a.2+1))

def halfTile (h : ℝ) (a : Cell) : Set Plane :=
  Ioc (h*a.1) (h*(a.1+1)) ×ˢ Ioc (h*a.2) (h*(a.2+1))

private theorem same_index {h u : ℝ} (he : 0<h) {i j : ℤ}
    (hi : u ∈ Ioc (h*i) (h*(i+1))) (hj : u ∈ Ioc (h*j) (h*(j+1))) : i=j := by
  have bound {a b : ℤ} (hab : a<b) : h*((a:ℝ)+1) ≤ h*b := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show a+1 ≤ b by omega)) he.le
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim ((not_lt_of_ge (hi.2.trans (bound lt))) hj.1)
  · exact eq
  · exact False.elim ((not_lt_of_ge (hj.2.trans (bound gt))) hi.1)

theorem area (F : Finset Cell) {h : ℝ} (he : 0<h) :
    volume (⋃ a ∈ F, tile h a) = (F.card : ENNReal) * (ENNReal.ofReal h)^2 := by
  have dis : (↑F : Set Cell).PairwiseDisjoint (halfTile h) := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro p pi pj
    exact ne (Prod.ext (same_index he pi.1 pj.1) (same_index he pi.2 pj.2))
  have areaO (a : Cell) : volume (halfTile h a) = (ENNReal.ofReal h)^2 := by
    rw [halfTile,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc]
    rw [show h*((a.1:ℝ)+1)-h*a.1 = h by ring,show h*((a.2:ℝ)+1)-h*a.2 = h by ring,sq]
  have areaC (a : Cell) : volume (tile h a) = (ENNReal.ofReal h)^2 := by
    rw [tile,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
    rw [show h*((a.1:ℝ)+1)-h*a.1 = h by ring,show h*((a.2:ℝ)+1)-h*a.2 = h by ring,sq]
  have small : (⋃ a ∈ F, halfTile h a) ⊆ ⋃ a ∈ F, tile h a := by
    intro p hp
    obtain ⟨a,hp⟩ := mem_iUnion.mp hp
    obtain ⟨ha,hp⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,⟨⟨hp.1.1.le,hp.1.2⟩,⟨hp.2.1.le,hp.2.2⟩⟩⟩⟩
  apply le_antisymm
  · calc
      _ ≤ ∑ a ∈ F, volume (tile h a) := measure_biUnion_finset_le _ _
      _ = _ := by simp [areaC,nsmul_eq_mul]
  · have m := measure_mono (μ := (volume : Measure Plane)) small
    rw [measure_biUnion_finset dis (fun _ _ => measurableSet_Ioc.prod measurableSet_Ioc)] at m
    simpa [areaO,nsmul_eq_mul] using m

end KoizumiClosedGrid

namespace KoizumiSampling
open KoizumiCornerBounds KoizumiOpenSquares Metric Set MeasureTheory

def point (h : ℝ) (a : Site) : Pt := (h*a.1,h*a.2)
noncomputable def index (h : ℝ) (p : Pt) : Site := (⌊p.1/h⌋,⌊p.2/h⌋)

private theorem coordinate {h : ℝ} (hh : 0<h) (x : ℝ) :
    h*(⌊x/h⌋:ℤ)≤x ∧ x≤h*((⌊x/h⌋:ℤ)+1:ℝ) := by
  constructor
  · have := (le_div_iff₀ hh).mp (Int.floor_le (x/h))
    linarith
  · have := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x/h))
    linarith

theorem occupied (K : Set Pt) (hk : IsCompact K) (h : ℝ) (hh : 0<h) :
    ∃ F : Finset Site, volume K ≤ (F.card:ENNReal)*(ENNReal.ofReal h)^2 ∧
      ∀ a∈F, ∃ x∈K, dist (point h a) x ≤ h := by
  classical
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall (0:Pt)
  let lo : ℤ := ⌊-R/h⌋
  let hi : ℤ := ⌊R/h⌋
  let axis := Finset.Icc lo hi
  let F := (axis ×ˢ axis).filter (fun a => ∃ x∈K, index h x=a)
  have mem {x : Pt} (hx : x∈K) : index h x∈F := by
    have hb : |x.1|≤R ∧ |x.2|≤R := by
      have h : dist x (0:Pt)≤R := hR hx
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at h
      simpa only [Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff] using h
    have one {z : ℝ} (hz : |z|≤R) : ⌊z/h⌋∈axis := by
      apply Finset.mem_Icc.mpr
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hz).1 hh.le),
        Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hz).2 hh.le)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨one hb.1,one hb.2⟩,x,hx,rfl⟩
  have cov : K ⊆ ⋃ a∈F, KoizumiClosedGrid.tile h a := by
    intro x hx
    exact mem_iUnion.mpr ⟨index h x,mem_iUnion.mpr ⟨mem hx,coordinate hh x.1,coordinate hh x.2⟩⟩
  refine ⟨F,(measure_mono cov).trans_eq (KoizumiClosedGrid.area F hh),?_⟩
  intro a ha
  obtain ⟨_,x,hx,rfl⟩ := Finset.mem_filter.mp ha
  refine ⟨x,hx,?_⟩
  have one (z : ℝ) : |h*(⌊z/h⌋:ℤ)-z|≤h := by
    obtain ⟨low,up⟩ := coordinate hh z
    rw [abs_of_nonpos (by linarith)];linarith
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le (one _) (one _)

end KoizumiSampling

namespace KoizumiApexCorrection
open KoizumiOpenSquares KoizumiCornerBounds KoizumiEuclideanTransfer

theorem correct {p q r : Pt} {T e : ℝ} (he : 0≤e)
    (gap : |area2 p q r-T|≤e*max |q.1-p.1| |q.2-p.2|) :
    ∃ s : Pt, dist s r≤e ∧ area2 p q s=T := by
  let d := T-area2 p q r
  have hd : |d|≤e*max |q.1-p.1| |q.2-p.2| := by simpa [d,abs_sub_comm] using gap
  rcases le_total |q.1-p.1| |q.2-p.2| with h|h
  · rw [max_eq_right h] at hd
    by_cases hz : q.2-p.2=0
    · have hd0 : d=0 := by simpa [hz] using hd
      exact ⟨r,by simpa using he,by dsimp [d] at hd0;linarith⟩
    have eb : |d/(q.2-p.2)|≤e := by rw [abs_div];exact (div_le_iff₀ (abs_pos.mpr hz)).2 hd
    refine ⟨(r.1-d/(q.2-p.2),r.2),?_,?_⟩
    · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq];simpa using max_le eb he
    · dsimp [d,area2];field_simp;ring
  · rw [max_eq_left h] at hd
    by_cases hz : q.1-p.1=0
    · have hd0 : d=0 := by simpa [hz] using hd
      exact ⟨r,by simpa using he,by dsimp [d] at hd0;linarith⟩
    have eb : |d/(q.1-p.1)|≤e := by rw [abs_div];exact (div_le_iff₀ (abs_pos.mpr hz)).2 hd
    refine ⟨(r.1,r.2+d/(q.1-p.1)),?_,?_⟩
    · rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq];simpa using max_le he eb
    · dsimp [d,area2];field_simp;ring

def size (a b : Site) : ℤ := max |b.1-a.1| |b.2-a.2|

theorem cycle (a b c : Site) : det b c a=det a b c := by unfold det;ring

private theorem distance_le (a b : Site) : distanceSq a b ≤ 2*(size a b)^2 := by
  have hx : |b.1-a.1| ≤ size a b := le_max_left .. 
  have hy : |b.2-a.2| ≤ size a b := le_max_right ..
  have x := mul_self_le_mul_self (abs_nonneg _) hx
  have y := mul_self_le_mul_self (abs_nonneg _) hy
  rw [← sq,← sq,sq_abs] at x y
  dsimp [distanceSq];nlinarith

theorem from_base_gaps {F : Finset Site} {T : ℤ}
    (all : ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*size a b < |det a b c-T|) :
    ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*diameterSq a b c < (|det a b c|-T)^2 := by
  have signed (a b c : Site) (ha : a∈F) (hb : b∈F) (hc : c∈F) :
      4*diameterSq a b c < (det a b c-T)^2 := by
    have one (i j k : Site) (hi : i∈F) (hj : j∈F) (hk : k∈F) :
        4*distanceSq i j < (det i j k-T)^2 := by
      have gap := all i hi j hj k hk
      have nn : 0 ≤ size i j := (abs_nonneg _).trans (le_max_left ..)
      have strict := mul_self_lt_mul_self (show 0≤4*size i j by positivity) gap
      rw [← sq,← sq,sq_abs] at strict
      nlinarith [distance_le i j,sq_nonneg (size i j)]
    have h₁ := one _ _ _ ha hb hc
    have h₂ := one _ _ _ hb hc ha
    have h₃ := one _ _ _ hc ha hb
    rw [cycle a b c] at h₂
    rw [cycle b c a,cycle a b c] at h₃
    dsimp [diameterSq];simp only [max_def];split_ifs <;> assumption
  intro a ha b hb c hc
  rcases le_or_gt 0 (det a b c) with hp|hn
  · simpa [abs_of_nonneg hp] using signed a b c ha hb hc
  · have flip : det b a c = -det a b c := by unfold det;ring
    have symm (i j : Site) : distanceSq i j=distanceSq j i := by unfold distanceSq;ring
    have dflip : diameterSq b a c=diameterSq a b c := by
      unfold diameterSq;rw [symm b a,symm a c,symm c b,max_comm (distanceSq c a)]
    simpa [abs_of_neg hn,flip,dflip] using signed b a c hb ha hc

end KoizumiApexCorrection

namespace KoizumiConverse
open Set Metric MeasureTheory KoizumiCornerBounds KoizumiOpenSquares
open KoizumiEuclideanTransfer KoizumiSampling KoizumiApexCorrection

private theorem scaled_det (a b c : Site) (h : ℝ) :
    area2 (point h a) (point h b) (point h c)=h^2*(det a b c:ℝ) := by
  simp [area2,point,det];ring

private theorem scaled_size (a b : Site) (h : ℝ) (hh : 0<h) :
    max |(point h b).1-(point h a).1| |(point h b).2-(point h a).2| = h*(size a b:ℝ) := by
  dsimp [point,size];push_cast
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos hh,mul_max_of_nonneg _ _ hh.le]

theorem compact_sampling {K : Set Pt} (hk : IsCompact K)
    (avoid : ∀ p∈K, ∀ q∈K, ∀ r∈K, |area2 p q r|/2 ≠ 1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (N : ℕ) (h : ℝ), 0<h → h^2*N=1 → 5*h<δ →
      ∃ F : Finset Site, volume K ≤ (F.card:ENNReal)*(ENNReal.ofReal h)^2 ∧
        ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*diameterSq a b c < (|det a b c|-2*(N:ℤ))^2 := by
  let f := fun t : Pt × Pt × Pt => area2 t.1 t.2.1 t.2.2
  have cf : Continuous f := by unfold f area2;fun_prop
  have thin : K ×ˢ (K ×ˢ K) ⊆ {t : Pt × Pt × Pt | f t ≠ 2} := by
    intro t ht eq
    exact avoid _ ht.1 _ ht.2.1 _ ht.2.2 (by change f t=2 at eq;change |f t|/2=1;rw [eq];norm_num)
  obtain ⟨δ,hδ,safe⟩ := (hk.prod (hk.prod hk)).exists_thickening_subset_open
    (isOpen_ne_fun cf continuous_const) thin
  refine ⟨δ,hδ,?_⟩
  intro N h hh norm small
  obtain ⟨F,measureF,near⟩ := occupied K hk h hh
  refine ⟨F,measureF,from_base_gaps ?_⟩
  intro a ha b hb c hc
  by_contra! bad
  have badR : |(det a b c:ℝ)-2*(N:ℝ)|≤4*(size a b:ℝ) := by exact_mod_cast bad
  have gp : |area2 (point h a) (point h b) (point h c)-2| ≤
      (4*h)*max |(point h b).1-(point h a).1| |(point h b).2-(point h a).2| := by
    rw [scaled_det,scaled_size _ _ _ hh,
      show h^2*(det a b c:ℝ)-2 = h^2*((det a b c:ℝ)-2*N) by linarith only [norm],
      abs_mul,abs_of_nonneg (sq_nonneg h)]
    nlinarith only [mul_le_mul_of_nonneg_left badR (sq_nonneg h)]
  obtain ⟨s,hs,area⟩ := correct (by positivity) gp
  obtain ⟨p,hp,ap⟩ := near a ha
  obtain ⟨q,hq,bq⟩ := near b hb
  obtain ⟨r,hr,cr⟩ := near c hc
  have sr : dist s r < δ := by linarith [dist_triangle s (point h c) r]
  apply safe (show (point h a,point h b,s) ∈ thickening δ (K ×ˢ (K ×ˢ K)) from ?_) area
  exact mem_thickening_iff.mpr ⟨(p,q,r),⟨hp,hq,hr⟩,by
    rw [Prod.dist_eq];apply max_lt
    · change dist (point h a) p<δ;linarith
    · change dist (point h b,s) (q,r)<δ
      rw [Prod.dist_eq];exact max_lt (show dist (point h b) q<δ by linarith) sr⟩

end KoizumiConverse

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

namespace KoizumiNormalize
open KoizumiCornerBounds KoizumiEuclideanTransfer

theorem normalize (F : Finset Site) (N : ℕ)
    (ok : ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*diameterSq a b c < (|det a b c|-2*(N:ℤ))^2) :
    ∃ G : Finset Site, G.card=F.card ∧
      (∀ a∈G, |a.1|≤(N:ℤ) ∧ |a.2|≤(N:ℤ)) ∧
      ∀ a∈G, ∀ b∈G, ∀ c∈G, 4*diameterSq a b c < (|det a b c|-2*(N:ℤ))^2 := by
  classical
  rcases F.eq_empty_or_nonempty with eq|ne
  · exact ⟨F,rfl,by simp [eq],ok⟩
  obtain ⟨o,ho⟩ := ne
  let G := F.image (fun p => p-o)
  have card : G.card=F.card := Finset.card_image_of_injective _ (fun _ _ eq => by simpa using congrArg (fun z : Site => z+o) eq)
  have pos (x y : ℤ) (hs : (x-y)^2 < (N:ℤ)^2) : |x-y|≤(N:ℤ) := by
    by_contra! hn
    have sqh := mul_self_lt_mul_self (Int.natCast_nonneg N) hn
    rw [←sq,←sq,sq_abs] at sqh
    omega
  refine ⟨G,card,?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    have gap := ok o ho o ho a ha
    have d₀ : det o o a=0 := by simp [det]
    rw [d₀,abs_zero,zero_sub,neg_sq] at gap
    have le : distanceSq o a ≤ diameterSq o o a :=
      (le_max_left ..).trans (le_max_right ..)
    unfold distanceSq at le
    exact ⟨pos _ _ (by nlinarith [sq_nonneg (o.2-a.2)]),
      pos _ _ (by nlinarith [sq_nonneg (o.1-a.1)])⟩
  · intro a ha b hb c hc
    obtain ⟨A,hA,ea⟩ := Finset.mem_image.mp ha
    obtain ⟨B,hB,eb⟩ := Finset.mem_image.mp hb
    obtain ⟨C,hC,ec⟩ := Finset.mem_image.mp hc
    rw [←ea,←eb,←ec]
    have diff (x y z : ℤ) : (x-z)-(y-z)=x-y := by ring
    simpa [diameterSq,distanceSq,det,diff] using ok A hA B hB C hC

end KoizumiNormalize

namespace KoizumiMaximum
open Set KoizumiCornerBounds KoizumiEuclideanTransfer KoizumiLimit

private noncomputable def window (N : ℕ) : Finset Site :=
  Finset.Icc (-(N:ℤ)) (N:ℤ) ×ˢ Finset.Icc (-(N:ℤ)) (N:ℤ)

private theorem card_le_window (N : ℕ) {F : Finset Site} (ok : valid N F) :
    F.card≤(window N).card := by
  classical
  obtain ⟨G,card,inside,_⟩ := KoizumiNormalize.normalize F N ok
  rw [←card]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hx,hy⟩ := inside a ha
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hx),Finset.mem_Icc.mpr (abs_le.mp hy)⟩

theorem exists_maximum (N : ℕ) :
    ∃ W : Finset Site, valid N W ∧ ∀ F : Finset Site, valid N F → F.card≤W.card := by
  classical
  let S := (Finset.range ((window N).card+1)).filter
    (fun k => ∃ F : Finset Site, valid N F ∧ F.card=k)
  have empty : valid N ∅ := by simp [valid]
  have zero : 0∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),∅,empty,rfl⟩
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image id ⟨0,zero⟩
  obtain ⟨_,W,ok,card⟩ := Finset.mem_filter.mp hk
  refine ⟨W,ok,?_⟩
  intro F hF
  rw [card]
  apply hmax F.card
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (card_le_window N hF)),
    F,hF,rfl⟩

theorem attained (N : ℕ) :
    ∃ W : Finset Site, valid N W ∧ ratio N = ENNReal.ofReal ((W.card:ℝ)/N) := by
  obtain ⟨W,hW,upper⟩ := exists_maximum N
  refine ⟨W,hW,le_antisymm ?_ ?_⟩
  · apply iSup_le;intro F
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (by exact_mod_cast upper F.val F.property) (Nat.cast_nonneg N)
  · exact le_iSup (fun F : {F : Finset Site // valid N F} =>
      ENNReal.ofReal ((F.val.card:ℝ)/N)) ⟨W,hW⟩

end KoizumiMaximum

#print axioms KoizumiEuclideanTransfer.koizumi_transfer
#print axioms KoizumiLimit.tendsto_ratio
#print axioms KoizumiMaximum.attained
