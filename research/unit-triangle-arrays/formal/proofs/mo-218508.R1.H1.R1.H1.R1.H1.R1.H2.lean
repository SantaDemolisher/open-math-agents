import OMAReductions.R_mo_218508_R1_H1_R1_H1_R1_H1_R1

namespace IntegerDeterminantRounding
abbrev Pt := ℚ × ℚ
abbrev Cell := ℤ × ℤ

def wedge (u v : Pt) : ℚ := u.1*v.2-u.2*v.1
def det (a b c : Pt) : ℚ := wedge (b-a) (c-a)
def length (a : Pt) : ℚ := |a.1|+|a.2|
def grid (p : Pt) : Cell := (⌊p.1⌋,⌊p.2⌋)
def cast (p : Cell) : Pt := ((p.1:ℚ),(p.2:ℚ))
def error (p : Pt) : Pt := cast (grid p)-p

private theorem edge_error (a b : Pt) :
    |(error a-error b).1| ≤ 1 ∧ |(error a-error b).2| ≤ 1 := by
  have one (u v : ℚ) : |((⌊u⌋:ℤ):ℚ)-u-(((⌊v⌋:ℤ):ℚ)-v)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le u,Int.floor_le v,Int.lt_floor_add_one u,Int.lt_floor_add_one v]
  exact ⟨one _ _,one _ _⟩

private theorem bounded_wedge {u : Pt} (hu : |u.1| ≤ 1 ∧ |u.2| ≤ 1) (v : Pt) :
    |wedge u v| ≤ length v := by
  calc
    _ ≤ |u.1*v.2|+|u.2*v.1| := abs_sub _ _
    _ = |u.1| * |v.2| + |u.2| * |v.1| := by rw [abs_mul,abs_mul]
    _ ≤ 1*|v.2|+1*|v.1| := add_le_add
      (mul_le_mul_of_nonneg_right hu.1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _))
    _ = length v := by unfold length;ring

theorem rounding_bound (a b c : Pt) :
    |det (cast (grid a)) (cast (grid b)) (cast (grid c))-det a b c| ≤
      length (b-a)+length (c-a)+2 := by
  let U := b-a
  let V := c-a
  let X := error b-error a
  let Y := error c-error a
  have hx := edge_error b a
  have hy := edge_error c a
  have eq : det (cast (grid a)) (cast (grid b)) (cast (grid c))-det a b c =
      wedge X V-wedge Y U+wedge X Y := by
    dsimp [det,wedge,X,Y,U,V,error,cast,grid];ring
  have hxy := bounded_wedge hx Y
  have hY : length Y ≤ 2 := by unfold length;linarith only [hy.1,hy.2]
  rw [eq]
  calc
    _ ≤ |wedge X V-wedge Y U|+|wedge X Y| := abs_add_le _ _
    _ ≤ (|wedge X V|+|wedge Y U|)+|wedge X Y| := by gcongr;exact abs_sub _ _
    _ ≤ _ := by linarith only [bounded_wedge hx V,bounded_wedge hy U,hxy,hY]

theorem edge_length_error (a b : Pt) :
    length (cast (grid b)-cast (grid a)) ≤ length (b-a)+2 := by
  have h := edge_error b a
  have axis (u v : ℚ) (h : |((⌊u⌋:ℤ):ℚ)-u-(((⌊v⌋:ℤ):ℚ)-v)| ≤ 1) :
      |((⌊u⌋:ℤ):ℚ)-((⌊v⌋:ℤ):ℚ)| ≤ |u-v|+1 := by
    let t := ((⌊u⌋:ℤ):ℚ)-u-(((⌊v⌋:ℤ):ℚ)-v)
    calc
      _ = |(u-v)+(((⌊u⌋:ℤ):ℚ)-u-(((⌊v⌋:ℤ):ℚ)-v))| := congrArg abs (by ring)
      _ ≤ |u-v|+|t| := abs_add_le (u-v) t
      _ ≤ |u-v|+1 := by linarith only [show |t|≤1 from h]
  exact (add_le_add (axis b.1 a.1 h.1) (axis b.2 a.2 h.2)).trans_eq (by dsimp [length];ring)

end IntegerDeterminantRounding

namespace IntegerDeterminantTransfer
open IntegerDeterminantRounding

def scale (s : ℚ) (p : Pt) : Pt := (s*p.1,s*p.2)
def integerDet (a b c : Cell) : ℤ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def integerLen (a b : Cell) : ℤ := |b.1-a.1|+|b.2-a.2|
def far (a b : Pt) : ℚ := max |b.1-a.1| |b.2-a.2|

private theorem eq_floor_width (u v : ℚ) (h : (⌊u⌋:ℤ)=⌊v⌋) : |u-v|<1 := by
  have eq : ((⌊u⌋:ℤ):ℚ) = ((⌊v⌋:ℤ):ℚ) := by rw [h]
  rw [abs_lt];constructor <;> linarith [Int.floor_le u,Int.floor_le v,Int.lt_floor_add_one u,Int.lt_floor_add_one v]

private theorem grid_injective {F : Finset Pt} {e s : ℚ} (_he : 0<e) (hs : 0<s) (prod : s*e=4)
    (sep : ∀ a∈F, ∀ b∈F, a≠b → e<far a b) :
    Set.InjOn (fun a => grid (scale s a)) (F : Set Pt) := by
  intro a ha b hb h
  by_contra ne
  have ap := sep a ha b hb ne
  have x := eq_floor_width (s*b.1) (s*a.1) (congrArg Prod.fst h.symm)
  have y := eq_floor_width (s*b.2) (s*a.2) (congrArg Prod.snd h.symm)
  rw [← mul_sub,abs_mul,abs_of_pos hs] at x y
  rcases lt_max_iff.mp ap with ux|uy
  · linarith [mul_lt_mul_of_pos_left ux hs]
  · linarith [mul_lt_mul_of_pos_left uy hs]

private theorem scale_length (s : ℚ) (hs : 0<s) (a b : Pt) :
    length (scale s b-scale s a) = s*length (b-a) := by
  dsimp [scale,length]
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos hs]
  ring

private theorem scale_det (s : ℚ) (a b c : Pt) :
    det (scale s a) (scale s b) (scale s c)=s^2*det a b c := by
  dsimp [scale,det,wedge];ring

private theorem cyclic (a b c : Pt) : det a b c=det b c a := by dsimp [det,wedge];ring

private theorem longest {a b c : Pt} {F : Finset Pt} (ha : a∈F) (hb : b∈F) (hc : c∈F)
    {e : ℚ} (h : |det a b c-2| ≤ 2*e*max (length (b-a)) (max (length (c-b)) (length (a-c)))) :
    ∃ x∈F, ∃ y∈F, ∃ z∈F, |det x y z-2|≤2*e*length (y-x) := by
  rcases le_total (max (length (c-b)) (length (a-c))) (length (b-a)) with h1|h1
  · exact ⟨a,ha,b,hb,c,hc,by simpa [max_eq_left h1] using h⟩
  · rw [max_eq_right h1] at h
    rcases le_total (length (a-c)) (length (c-b)) with h2|h2
    · rw [max_eq_left h2,cyclic a b c] at h
      exact ⟨b,hb,c,hc,a,ha,h⟩
    · rw [max_eq_right h2,cyclic a b c,cyclic b c a] at h
      exact ⟨c,hc,a,ha,b,hb,h⟩

private theorem castDet (a b c : Cell) : det (cast a) (cast b) (cast c) = (integerDet a b c:ℚ) := by
  dsimp [det,wedge,integerDet,IntegerDeterminantRounding.cast];push_cast;ring
private theorem castLen (a b : Cell) : length (cast b-cast a) = (integerLen a b:ℚ) := by
  dsimp [length,integerLen,IntegerDeterminantRounding.cast];norm_cast


theorem local_transfer : OMA.R_mo_218508_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro B hB F e he sep near enough
  change (∀ a∈F, ∀ b∈F, a≠b → e<far a b) at sep
  change (∀ a∈F, ∀ b∈F, e*(length (b-a)+2*e)<1) at near
  have cardpos : 0<F.card := by
    by_contra! zero
    have z : F.card=0 := Nat.eq_zero_of_le_zero zero
    rw [z] at enough
    norm_num at enough
    linarith [show 0 ≤ (B:ℚ) by positivity]
  obtain ⟨o,ho⟩ := Finset.card_pos.mp cardpos
  have tiny := near o ho o ho
  simp [length] at tiny
  let s : ℚ := 4/e
  have hs : 0<s := by dsimp [s];positivity
  have se : s*e=4 := by dsimp [s];field_simp
  let f := fun a => grid (scale s a)
  let P := F.image f
  have cardP : P.card=F.card := Finset.card_image_of_injOn (grid_injective he hs se sep)
  let N : ℤ := ⌊2*s^2⌋
  have fLo : (N:ℚ) ≤ 2*s^2 := Int.floor_le _
  have fHi : 2*s^2 < (N:ℚ)+1 := Int.lt_floor_add_one _
  have Npos : 0<N := by
    apply Int.floor_pos.mpr
    have e1 : e<1 := by nlinarith [tiny]
    have s1 : 1<s := by dsimp [s];rw [lt_div_iff₀ he];linarith
    nlinarith [sq_nonneg (s-1)]
  have count : (B:ℤ)*N < P.card := by
    rw [cardP]
    have eq : (2*s^2)*e^2=32 := by calc
      _ = 2*(s*e)^2 := by ring
      _ = _ := by rw [se];norm_num
    have hmul := mul_le_mul_of_nonneg_right fLo (sq_nonneg e)
    have hbn := mul_le_mul_of_nonneg_left hmul (show (0:ℚ)≤B by positivity)
    rw [eq] at hbn
    have h : ((B:ℚ)*(N:ℚ))*e^2 < (F.card:ℚ)*e^2 := by nlinarith only [hbn,enough]
    exact_mod_cast (mul_lt_mul_iff_left₀ (sq_pos_of_pos he)).mp h
  refine ⟨N,P,Npos,count,?_⟩
  change (∃ a∈P, ∃ b∈P, ∃ c∈P, |integerDet a b c-N| ≤ integerLen a b) →
    ∃ a∈F, ∃ b∈F, ∃ c∈F, |det a b c-2|≤2*e*length (b-a)
  rintro ⟨X,hX,Y,hY,Z,hZ,good⟩
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hY
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hZ
  have two : a≠b ∨ b≠c := by
    by_contra! allsame
    obtain ⟨rfl,rfl⟩ := allsame
    simp [integerDet,integerLen,abs_of_pos Npos] at good
    omega
  let L := max (length (b-a)) (max (length (c-b)) (length (a-c)))
  have A : length (b-a)≤L := le_max_left _ _
  have B' : length (c-b)≤L := (le_max_left _ _).trans (le_max_right _ _)
  have C : length (a-c)≤L := (le_max_right _ _).trans (le_max_right _ _)
  have far_le (u v : Pt) : far u v ≤ length (v-u) := by
    dsimp [far,length];apply max_le <;> linarith [abs_nonneg (v.1-u.1),abs_nonneg (v.2-u.2)]
  have Lbig : 4<s*L := by
    rw [← se]
    apply mul_lt_mul_of_pos_left _ hs
    rcases two with n|n
    · exact (sep a ha b hb n).trans_le ((far_le a b).trans A)
    · exact (sep b hb c hc n).trans_le ((far_le b c).trans B')
  have bounds := rounding_bound (scale s a) (scale s b) (scale s c)
  have len := edge_length_error (scale s a) (scale s b)
  rw [scale_length s hs,scale_length s hs,scale_det] at bounds
  rw [scale_length s hs] at len
  have original : |det (cast (f a)) (cast (f b)) (cast (f c))-(N:ℚ)| ≤
      length (cast (f b)-cast (f a)) := by rw [castDet,castLen];exact_mod_cast good
  change |det (cast (f a)) (cast (f b)) (cast (f c))-s^2*det a b c| ≤ _ at bounds
  have CA : length (c-a)=length (a-c) := by dsimp [length];rw [abs_sub_comm c.1 a.1,abs_sub_comm c.2 a.2]
  rw [CA] at bounds
  have llo := (abs_le.mp bounds).1
  have lhi := (abs_le.mp bounds).2
  have olo := (abs_le.mp original).1
  have ohi := (abs_le.mp original).2
  have sla := mul_le_mul_of_nonneg_left A hs.le
  have slc := mul_le_mul_of_nonneg_left C hs.le
  have approx : |s^2*(det a b c-2)| ≤ 8*s*L := by
    rw [abs_le]
    constructor <;> linarith only [llo,lhi,olo,ohi,len,sla,slc,fLo,fHi,Lbig]
  have eq : 8*s*L=s^2*(2*e*L) := by
    calc
      _ = s*(2*(s*e))*L := by rw [se];ring
      _ = _ := by ring
  rw [abs_mul,abs_of_nonneg (sq_nonneg s),eq] at approx
  exact longest ha hb hc ((mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp approx)

end IntegerDeterminantTransfer

theorem OMA.solution : OMA.R_mo_218508_R1_H1_R1_H1_R1_H1_R1.H2 := IntegerDeterminantTransfer.local_transfer
