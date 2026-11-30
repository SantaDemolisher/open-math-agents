import OMAReductions.R_mo_218508_R1_H1_R3

namespace KoizumiCornerBounds
abbrev Site := ℤ × ℤ
def det (a b c : Site) : ℤ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
end KoizumiCornerBounds

namespace KoizumiOpenSquares
abbrev Pt := ℝ × ℝ
def area2 (a b c : Pt) : ℝ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
end KoizumiOpenSquares

namespace KoizumiEuclideanTransfer
open KoizumiCornerBounds
def distanceSq (a b : Site) := (a.1-b.1)^2+(a.2-b.2)^2
def diameterSq (a b c : Site) := max (distanceSq a b) (max (distanceSq b c) (distanceSq c a))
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

open Set Filter MeasureTheory KoizumiCornerBounds KoizumiOpenSquares
open KoizumiEuclideanTransfer KoizumiConverse KoizumiNormalize
open scoped Topology

theorem OMA.solution : OMA.R_mo_218508_R1_H1_R3.H2 := by
  intro K hk avoid
  have no : ∀ p∈K, ∀ q∈K, ∀ r∈K, |area2 p q r|/2 ≠ 1 := by
    simpa only [area2,OMA.S_mo_218508.cross,mul_comm] using avoid
  obtain ⟨δ,hδ,sample⟩ := compact_sampling hk no
  have tend : Tendsto (fun N : ℕ => (Real.sqrt (N:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [(tendsto_order.mp tend).2 (δ/5) (by positivity),eventually_gt_atTop 0]
    with N small hN
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let h := (Real.sqrt (N:ℝ))⁻¹
  have hh : 0<h := by dsimp [h];positivity
  have sq : h^2=(N:ℝ)⁻¹ := by dsimp [h];rw [inv_pow,Real.sq_sqrt hn.le]
  obtain ⟨F,vol,hF⟩ := sample N h hh (by rw [sq,inv_mul_cancel₀ hn.ne']) (by dsimp [h];linarith)
  obtain ⟨G,card,box,hG⟩ := normalize F N hF
  refine ⟨G,box,hG,?_⟩
  rw [card]
  have simpvol : (F.card:ENNReal)*(ENNReal.ofReal h)^2 =
      ENNReal.ofReal ((F.card:ℝ)/N) := by
    rw [← ENNReal.ofReal_pow hh.le,sq]
    simp only [div_eq_mul_inv,ENNReal.ofReal_mul (Nat.cast_nonneg F.card),ENNReal.ofReal_natCast]
  rwa [←simpvol]
