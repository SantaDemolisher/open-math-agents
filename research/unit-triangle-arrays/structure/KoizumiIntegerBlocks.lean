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

namespace KoizumiEuclideanTransfer
open KoizumiCornerBounds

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

end KoizumiEuclideanTransfer

namespace KoizumiApexCorrection
open KoizumiCornerBounds
theorem cycle (a b c : Site) : det b c a=det a b c := by unfold det;ring
end KoizumiApexCorrection

namespace KoizumiLimit
open KoizumiCornerBounds KoizumiEuclideanTransfer
def valid (N : ℕ) (F : Finset Site) :=
  ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*diameterSq a b c < (|det a b c|-2*(N:ℤ))^2
end KoizumiLimit

namespace KoizumiBlockBounds
open KoizumiCornerBounds

def moment (e f g x y z : ℤ) := e*(y-z)+f*(z-x)+g*(x-y)

theorem moment_le {e f g L : ℤ} (he : 0≤e ∧ e≤L) (hf : 0≤f ∧ f≤L)
    (hg : 0≤g ∧ g≤L) (x y z : ℤ) : |moment e f g x y z| ≤ L*span x y z := by
  have term (a : ℤ) (ha : 0≤a ∧ a≤L) (c : ℤ) : a*c≤L*max c 0 := by
    rcases le_or_gt c 0 with hc|hc
    · rw [max_eq_right hc,mul_zero];exact mul_nonpos_of_nonneg_of_nonpos ha.1 hc
    · rw [max_eq_left hc.le];exact mul_le_mul_of_nonneg_right ha.2 hc.le
  have upper (x y z : ℤ) : moment e f g x y z ≤ L*span x y z := by
    have mx : max (y-z) 0 + max (z-x) 0 + max (x-y) 0 = span x y z := by
      unfold span;omega
    rw [←mx,mul_add,mul_add]
    exact add_le_add (add_le_add (term e he _) (term f hf _)) (term g hg _)
  have neg : moment e f g (-x) (-y) (-z) = -moment e f g x y z := by unfold moment;ring
  have reverse : span (-x) (-y) (-z)=span x y z := by unfold span;omega
  have lower := upper (-x) (-y) (-z)
  rw [neg,reverse] at lower
  exact abs_le.mpr ⟨by omega,upper x y z⟩

def fits (L : ℤ) (e : Site) := (0≤e.1 ∧ e.1≤L) ∧ (0≤e.2 ∧ e.2≤L)
def zoom (k : ℤ) (a e : Site) : Site := (k*a.1+e.1,k*a.2+e.2)

theorem secondary {L : ℤ} {e f g : Site} (he : fits L e) (hf : fits L f)
    (hg : fits L g) : |det e f g|≤L^2 := by
  have eq : det e f g = moment e.1 f.1 g.1 e.2 f.2 g.2 := by dsimp [det,moment];ring
  rw [eq]
  have hspan : span e.2 f.2 g.2≤L := by unfold span;have := he.2;have := hf.2;have := hg.2;omega
  exact (moment_le he.1 hf.1 hg.1 _ _ _).trans (by rw [sq];exact mul_le_mul_of_nonneg_left hspan (by have := he.1;omega))

theorem block_bound {k L : ℤ} (hk : 0≤k) (a b c e f g : Site)
    (he : fits L e) (hf : fits L f) (hg : fits L g) :
    |det (zoom k a e) (zoom k b f) (zoom k c g)-k^2*det a b c| ≤
      k*L*widthSum a b c+L^2 := by
  let X := moment e.1 f.1 g.1 a.2 b.2 c.2
  let Y := moment e.2 f.2 g.2 a.1 b.1 c.1
  have eq : det (zoom k a e) (zoom k b f) (zoom k c g)-k^2*det a b c =
      k*(X-Y)+det e f g := by dsimp [zoom,det,X,Y,moment];ring
  have hx : |X|≤L*span a.2 b.2 c.2 := moment_le he.1 hf.1 hg.1 _ _ _
  have hy : |Y|≤L*span a.1 b.1 c.1 := moment_le he.2 hf.2 hg.2 _ _ _
  have hxy := (abs_sub X Y).trans (add_le_add hx hy)
  rw [eq]
  calc
    _ ≤ |k*(X-Y)|+|det e f g| := abs_add_le _ _
    _ ≤ k*(L*span a.2 b.2 c.2 + L*span a.1 b.1 c.1)+L^2 := by
      rw [abs_mul,abs_of_nonneg hk]
      exact add_le_add (mul_le_mul_of_nonneg_left hxy hk) (secondary he hf hg)
    _ = _ := by unfold widthSum;ring

end KoizumiBlockBounds

namespace KoizumiBlockTransfer
open KoizumiCornerBounds KoizumiEuclideanTransfer KoizumiBlockBounds

def length (a b : Site) := |b.1-a.1|+|b.2-a.2|

private theorem pair_bound {k L : ℤ} (hk : 0≤k) (a b c e f : Site)
    (he : fits L e) (hf : fits L f) :
    length (zoom k a e) (zoom k b f) ≤ k*widthSum a b c + 2*L := by
  have one (x y z E F : ℤ) (hE : 0≤E ∧ E≤L) (hF : 0≤F ∧ F≤L) :
      |(k*y+F)-(k*x+E)|≤k*span x y z+L := by
    have axis : |y-x| ≤ span x y z := by rw [abs_le];unfold span;omega
    have err : |F-E|≤L := by rw [abs_le];omega
    rw [show k*y+F-(k*x+E)=k*(y-x)+(F-E) by ring]
    calc
      _ ≤ |k*(y-x)|+|F-E| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg hk];exact add_le_add (mul_le_mul_of_nonneg_left axis hk) err
  unfold length zoom widthSum
  linarith only [one a.1 b.1 c.1 e.1 f.1 he.1 hf.1,one a.2 b.2 c.2 e.2 f.2 he.2 hf.2]

theorem amplified_gap {k T : ℤ} (hk : 2≤k) (a b c e f g : Site)
    (he : fits (k-2) e) (hf : fits (k-2) f) (hg : fits (k-2) g)
    (gap : widthSum a b c < |det a b c-T|) :
    2*length (zoom k a e) (zoom k b f) <
      |det (zoom k a e) (zoom k b f) (zoom k c g)-k^2*T| := by
  let D := det (zoom k a e) (zoom k b f) (zoom k c g)
  let d := det a b c
  let W := widthSum a b c
  have hgap : W+1≤|d-T| := by dsimp [W,d];omega
  have orig := mul_le_mul_of_nonneg_left hgap (sq_nonneg k)
  have rel : k^2*|d-T| ≤ |D-k^2*T|+|D-k^2*d| := by
    calc
      k^2*|d-T| = |k^2*(d-T)| := by rw [abs_mul,abs_of_nonneg (sq_nonneg k)]
      _ = |(D-k^2*T)-(D-k^2*d)| := congrArg abs (by ring)
      _ ≤ _ := abs_sub _ _
  have err : |D-k^2*d|≤k*(k-2)*W+(k-2)^2 := block_bound (by omega) a b c e f g he hf hg
  have edge : length (zoom k a e) (zoom k b f)≤k*W+2*(k-2) :=
    pair_bound (by omega) a b c e f he hf
  change 2*length (zoom k a e) (zoom k b f) < |D-k^2*T|
  nlinarith only [orig,rel,err,edge]

theorem of_length_gaps {F : Finset Site} (T : ℤ)
    (all : ∀ a∈F, ∀ b∈F, ∀ c∈F, 2*length a b < |det a b c-T|) :
    ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*diameterSq a b c < (|det a b c|-T)^2 := by
  have signed (a b c : Site) (ha : a∈F) (hb : b∈F) (hc : c∈F) :
      4*diameterSq a b c < (det a b c-T)^2 := by
    have one (i j k : Site) (hi : i∈F) (hj : j∈F) (hk : k∈F) :
        4*distanceSq i j < (det i j k-T)^2 := by
      have gap := all i hi j hj k hk
      have nn : 0≤length i j := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have strict := mul_self_lt_mul_self (show 0≤2*length i j by positivity) gap
      rw [← sq,← sq,sq_abs] at strict
      unfold distanceSq length at *
      nlinarith only [strict,sq_abs (j.1-i.1),sq_abs (j.2-i.2),
        mul_nonneg (abs_nonneg (j.1-i.1)) (abs_nonneg (j.2-i.2))]
    have h₁ := one _ _ _ ha hb hc
    have h₂ := one _ _ _ hb hc ha
    have h₃ := one _ _ _ hc ha hb
    rw [KoizumiApexCorrection.cycle a b c] at h₂
    rw [KoizumiApexCorrection.cycle b c a,KoizumiApexCorrection.cycle a b c] at h₃
    dsimp [diameterSq];simp only [max_def];split_ifs <;> assumption
  intro a ha b hb c hc
  rcases le_or_gt 0 (det a b c) with hp|hn
  · simpa [abs_of_nonneg hp] using signed a b c ha hb hc
  · have flip : det b a c = -det a b c := by unfold det;ring
    have symm (i j : Site) : distanceSq i j=distanceSq j i := by unfold distanceSq;ring
    have dflip : diameterSq b a c=diameterSq a b c := by
      unfold diameterSq;rw [symm b a,symm a c,symm c b,max_comm (distanceSq c a)]
    simpa [abs_of_neg hn,flip,dflip] using signed b a c hb ha hc

end KoizumiBlockTransfer

namespace KoizumiBlockConstruction
open KoizumiCornerBounds KoizumiEuclideanTransfer KoizumiBlockBounds
open KoizumiBlockTransfer KoizumiLimit

private def digits {k : ℕ} (u : Fin (k-1) × Fin (k-1)) : Site := (u.1.val,u.2.val)

private theorem fit {k : ℕ} (u : Fin (k-1) × Fin (k-1)) : fits ((k:ℤ)-2) (digits u) := by
  have x := u.1.isLt
  have y := u.2.isLt
  unfold fits digits
  constructor <;> constructor <;> dsimp <;> omega

private theorem uniq {k : ℕ} (hk : 2≤k) (x y : ℤ) (u v : Fin (k-1))
    (eq : (k:ℤ)*x+u.val=k*y+v.val) : x=y ∧ u=v := by
  have hu := u.isLt
  have hv := v.isLt
  have key {a b : ℤ} (lt : a<b) : (k:ℤ)*a+k≤k*b := by
    have h := mul_le_mul_of_nonneg_left (show a+1≤b by omega) (Int.natCast_nonneg k)
    linarith
  have xy : x=y := by
    rcases lt_trichotomy x y with lt|eq|gt
    · have := key lt;omega
    · exact eq
    · have := key gt;omega
  exact ⟨xy,Fin.ext (by rw [xy] at eq;omega)⟩

theorem block (M k : ℕ) (hk : 2≤k) (F : Finset Site) (ok : valid M F) :
    ∃ G : Finset Site, G.card=(k-1)^2*F.card ∧ valid (k^2*M) G := by
  classical
  let B := Fin (k-1) × Fin (k-1)
  let enc (t : Site × B) := zoom k t.1 (digits t.2)
  let dom := F ×ˢ (Finset.univ : Finset B)
  let G := dom.image enc
  have inject : Function.Injective enc := by
    rintro ⟨⟨a,b⟩,⟨u,v⟩⟩ ⟨⟨c,d⟩,⟨s,t⟩⟩ eq
    have xx := uniq hk a c u s (congrArg Prod.fst eq)
    have yy := uniq hk b d v t (congrArg Prod.snd eq)
    rcases xx with ⟨rfl,rfl⟩;rcases yy with ⟨rfl,rfl⟩;rfl
  refine ⟨G,?_,?_⟩
  · dsimp [G];rw [Finset.card_image_of_injective _ inject]
    simp [dom,B,pow_two,mul_comm]
  · apply of_length_gaps
    intro p hp q hq r hr
    obtain ⟨⟨a,e⟩,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨b,f⟩,hb,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨⟨c,g⟩,hc,rfl⟩ := Finset.mem_image.mp hr
    have gap := euclidean_to_axis a b c (2*(M:ℤ)) (by positivity)
      (ok a (Finset.mem_product.mp ha).1 b (Finset.mem_product.mp hb).1 c (Finset.mem_product.mp hc).1)
    have scaled := amplified_gap (show 2≤(k:ℤ) by exact_mod_cast hk)
      a b c (digits e) (digits f) (digits g) (fit e) (fit f) (fit g) gap
    change 2*length (enc (a,e)) (enc (b,f)) < |det (enc (a,e)) (enc (b,f)) (enc (c,g))-2*((k^2*M:ℕ):ℤ)|
    push_cast
    convert scaled using 2;ring

end KoizumiBlockConstruction

#print axioms KoizumiBlockConstruction.block
