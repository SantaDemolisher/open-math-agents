import BinarySquareWeights

/- SevenSupportPrefix14 -/
namespace SevenSupportPrefix14

def sums (s : Finset ℕ) : Finset ℕ :=
  (s.product s).image (fun p => p.1 + p.2)

theorem mem_sums {s : Finset ℕ} {x : ℕ} :
    x ∈ sums s ↔ ∃ i ∈ s, ∃ j ∈ s, i+j=x := by
  simp only [sums, Finset.mem_image, Finset.mem_product, Prod.exists]
  aesop

/-- Appending a mark above the largest mark creates at least two new pair sums. -/
theorem prefix_growth (s : Finset ℕ) (a x : ℕ) (ha : a ∈ s)
    (hu : ∀ i ∈ s, i ≤ a) (hx : a < x) :
    (sums s).card + 2 ≤ (sums (insert x s)).card := by
  have upper (y : ℕ) (hy : y ∈ sums s) : y ≤ a+a := by
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_sums.mp hy
    exact Nat.add_le_add (hu i hi) (hu j hj)
  have fresh : a+x ∉ sums s := by
    intro h
    have := upper _ h
    omega
  have fresh' : x+x ∉ insert (a+x) (sums s) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · have := upper _ h
      omega
  have sub : insert (x+x) (insert (a+x) (sums s)) ⊆ sums (insert x s) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact mem_sums.mpr ⟨x, by simp, x, by simp, rfl⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact mem_sums.mpr ⟨a, Finset.mem_insert_of_mem ha, x, by simp, rfl⟩
    · obtain ⟨i, hi, j, hj, rfl⟩ := mem_sums.mp hy
      exact mem_sums.mpr ⟨i, Finset.mem_insert_of_mem hi, j, Finset.mem_insert_of_mem hj, rfl⟩
  have h := Finset.card_le_card sub
  simpa only [Finset.card_insert_of_notMem fresh', Finset.card_insert_of_notMem fresh,
    Nat.add_assoc] using h

end SevenSupportPrefix14

/- SevenSupportOutlier14 -/
namespace SevenSupportOutlier14

/-- Let T be the existing pair sums. If x+S avoids T, the next sumset
contains all |T| old sums and |S| translated marks, plus the largest sum. -/
theorem disjoint_extension (s t u : Finset ℕ) (x : ℕ)
    (hold : t ⊆ u) (hshift : ∀ i ∈ s, x+i ∈ u)
    (hdis : ∀ i ∈ s, x+i ∉ t) (hmax : ∀ i ∈ s, i < x)
    (hxx : x+x ∈ u) (hxxfresh : x+x ∉ t) :
    t.card + s.card + 1 ≤ u.card := by
  let v : Finset ℕ := s.image (x + ·)
  have hvcard : v.card = s.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact Nat.add_left_cancel hab
  have hd : Disjoint t v := by
    refine Finset.disjoint_left.mpr ?_
    intro y hyt hyv
    rcases Finset.mem_image.mp hyv with ⟨i, hi, rfl⟩
    exact hdis i hi hyt
  have fresh : x+x ∉ t ∪ v := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hxxfresh h
    · rcases Finset.mem_image.mp h with ⟨i, hi, he⟩
      have := hmax i hi
      omega
  have incl : insert (x+x) (t ∪ v) ⊆ u := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hxx
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hold hy
    · rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      exact hshift i hi
  have h := Finset.card_le_card incl
  simpa only [Finset.card_insert_of_notMem fresh, Finset.card_union_of_disjoint hd, hvcard] using h

end SevenSupportOutlier14

/- SevenSupportShapeStep14 -/
namespace SevenSupportShapeStep14

open SevenSupportPrefix14 SevenSupportOutlier14
open scoped Pointwise

theorem minimal_card {s : Finset ℕ} (h : s.Nonempty) : 2*s.card-1 ≤ (sums s).card := by
  have eq : sums s = s+s := by
    ext x
    rw [mem_sums,Finset.mem_add]
  rw [eq,two_mul]
  exact cauchy_davenport_add_of_linearOrder_isCancelAdd h h

/-- At every prefix of length at least four with at most twice as many
pair sums as marks after extension, the next mark stays in the original
lattice and is at most twice the previous maximum. -/
theorem extension_bound (s : Finset ℕ) (a x d : ℕ) (ha : a ∈ s)
    (hu : ∀ i ∈ s, i≤a) (hx : a<x) (lattice : ∀ i ∈ s, d∣i)
    (size : 4 ≤ s.card)
    (budget : (sums (insert x s)).card≤2*(s.card+1)) : d∣x ∧ x≤2*a := by
  have minimal := minimal_card (⟨a,ha⟩ : s.Nonempty)
  have shared : ∃ i ∈ s, x+i ∈ sums s := by
    by_contra! none
    have hsub : sums s ⊆ sums (insert x s) := by
      intro y hy
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_sums.mp hy
      exact mem_sums.mpr ⟨i,Finset.mem_insert_of_mem hi,j,Finset.mem_insert_of_mem hj,rfl⟩
    have shift : ∀ i ∈ s, x+i ∈ sums (insert x s) := by
      intro i hi
      exact mem_sums.mpr ⟨x,by simp,i,Finset.mem_insert_of_mem hi,rfl⟩
    have tail : x+x ∉ sums s := by
      intro h
      obtain ⟨i,hi,j,hj,e⟩ := mem_sums.mp h
      have := hu i hi
      have := hu j hj
      omega
    have h := disjoint_extension s (sums s) (sums (insert x s)) x hsub shift none
      (fun i hi => lt_of_le_of_lt (hu i hi) hx) (mem_sums.mpr ⟨x,by simp,x,by simp,rfl⟩) tail
    omega
  obtain ⟨i,hi,hy⟩ := shared
  obtain ⟨j,hj,k,hk,eq⟩ := mem_sums.mp hy
  have idvd := lattice i hi
  have combined : d ∣ x+i := eq ▸ dvd_add (lattice j hj) (lattice k hk)
  have upj := hu j hj
  have upk := hu k hk
  have diff := Nat.dvd_sub combined idvd
  exact ⟨by simpa using diff,by omega⟩

end SevenSupportShapeStep14

/- SevenSupportAffine14 -/
namespace SevenSupportAffine14

open SevenSupportPrefix14

/-- Translation and positive dilation preserve the number of pair sums.
This permits transfer between a physical exponent set and its integer
coordinates inside a containing arithmetic progression. -/
theorem affine_sums (s : Finset ℕ) (b d : ℕ) :
    sums (s.image (fun x => b+d*x)) =
      (sums s).image (fun y => (b+b)+d*y) := by
  ext z
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sums.mp h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨i+j,mem_sums.mpr ⟨i,hi,j,hj,rfl⟩,by ring⟩
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_sums.mp hy
    exact mem_sums.mpr ⟨b+d*i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,
      b+d*j,Finset.mem_image.mpr ⟨j,hj,rfl⟩,by ring⟩

theorem affine_card (s : Finset ℕ) (b d : ℕ) (hd : 0<d) :
    (sums (s.image (fun x => b+d*x))).card = (sums s).card := by
  rw [affine_sums]
  apply Finset.card_image_of_injective
  intro i j hij
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)

theorem affine_support_card (s : Finset ℕ) (b d : ℕ) (hd : 0<d) :
    (s.image (fun x => b+d*x)).card=s.card := by
  apply Finset.card_image_of_injective
  intro i j hij
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)

end SevenSupportAffine14

/- SevenSupportNormalized14 -/
namespace SevenSupportNormalized14

open SevenSupportPrefix14 SevenSupportShapeStep14 SevenSupportAffine14

def next (l : List ℕ) : List (List ℕ) :=
  let a := l.getLastD 0
  ((List.range (2*a+1)).filter fun x =>
    decide (a<x ∧ (sums (insert x l.toFinset)).card≤2*(l.length+1))).map fun x => l++[x]

/-- Extension from coordinates in a common lattice. The hypotheses are
about the physical next mark x, which need not initially lie in it. -/
theorem extend_coordinates (l : List ℕ) (d x : ℕ) (hd : 0<d)
    (last : l.getLastD 0 ∈ l.toFinset)
    (upper : ∀ i ∈ l.toFinset, i≤l.getLastD 0)
    (length_card : l.toFinset.card=l.length)
    (size : 4≤l.length) (hx : d*l.getLastD 0 < x)
    (budget : (sums (insert x (l.toFinset.image (fun i => 0+d*i)))).card≤2*(l.length+1)) :
    ∃ j : ℕ, x=d*j ∧ l++[j] ∈ next l := by
  let s := l.toFinset.image (fun i => 0+d*i)
  have scard : s.card=l.length := (affine_support_card _ _ _ hd).trans length_card
  have ha : d*l.getLastD 0 ∈ s :=
    Finset.mem_image.mpr ⟨l.getLastD 0,last,by simp⟩
  have hu : ∀ i ∈ s, i≤d*l.getLastD 0 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    simpa using Nat.mul_le_mul_left d (upper j hj)
  have lattice : ∀ i ∈ s, d∣i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j,by simp⟩
  obtain ⟨div,cap⟩ := extension_bound s (d*l.getLastD 0) x d ha hu hx lattice
    (by omega) (by simpa only [scard] using budget)
  obtain ⟨j,rfl⟩ := div
  have upperJ : j≤2*l.getLastD 0 := by
    apply Nat.le_of_mul_le_mul_left _ hd
    simpa only [Nat.mul_left_comm] using cap
  have lowerJ : l.getLastD 0<j := by
    by_contra! bad
    have := Nat.mul_le_mul_left d bad
    omega
  have setEq : (insert j l.toFinset).image (fun i => 0+d*i) = insert (d*j) s := by
    simp [s]
  have tally := affine_card (insert j l.toFinset) 0 d hd
  rw [setEq] at tally
  change (sums (insert (d*j) s)).card ≤ 2*(l.length+1) at budget
  refine ⟨j,rfl,?_⟩
  apply List.mem_map.mpr
  refine ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,rfl⟩
  exact decide_eq_true ⟨lowerJ,by omega⟩

/-- Exhaustive three-stage extension within a normalized lattice. -/
theorem final_list :
    ((([[0,1,2,3],[0,1,2,4],[0,2,3,4]] : List (List ℕ)).flatMap next).flatMap
      next).flatMap next =
      [[0,1,2,3,4,5,6],[0,1,2,3,4,5,7],[0,2,3,4,5,6,7]] := by decide

end SevenSupportNormalized14

/- SevenSupportListChain14 -/
namespace SevenSupportListChain14

open SevenSupportPrefix14 SevenSupportAffine14 SevenSupportNormalized14

def pool (k : ℕ) : List (List ℕ) :=
  match k with
  | 0 => [[0,1,2,3],[0,1,2,4],[0,2,3,4]]
  | j+1 => (pool j).flatMap next

def orderly (l : List ℕ) : Prop :=
  l.getLastD 0 ∈ l.toFinset ∧ (∀ i ∈ l.toFinset, i≤l.getLastD 0) ∧
  l.toFinset.card=l.length ∧ 4≤l.length

instance (l : List ℕ) : Decidable (orderly l) := by unfold orderly; infer_instance

private theorem pool_ok : ∀ j ∈ [0,1,2], ∀ l ∈ pool j, orderly l := by decide

/-- A coordinate description of an unscaled support prefix together with
its largest point. All prefixes use the same fixed positive dilation. -/
def state (j d : ℕ) (s : Finset ℕ) (largest : ℕ) : Prop :=
  ∃ l ∈ pool j, s=l.toFinset.image (fun i => 0+d*i) ∧ largest=d*l.getLastD 0

theorem extend_state {j d largest x : ℕ} {s : Finset ℕ}
    (stage : j ∈ [0,1,2]) (hd : 0<d) (h : state j d s largest) (hx : largest<x)
    (budget : (sums (insert x s)).card ≤ 2*(s.card+1)) :
    state (j+1) d (insert x s) x := by
  obtain ⟨l,hl,rfl,rfl⟩ := h
  obtain ⟨last,upper,card,size⟩ := pool_ok j stage l hl
  have oldcard := affine_support_card l.toFinset 0 d hd
  obtain ⟨q,rfl,hq⟩ := extend_coordinates l d x hd last upper card size hx (by omega)
  refine ⟨l++[q],List.mem_flatMap.mpr ⟨l,hl,hq⟩,?_,?_⟩
  · simp
  · simp

theorem final_state {d largest : ℕ} {s : Finset ℕ} (h : state 3 d s largest) :
    ∃ l ∈ ([[0,1,2,3,4,5,6],[0,1,2,3,4,5,7],[0,2,3,4,5,6,7]] : List (List ℕ)),
      s=l.toFinset.image (fun i => 0+d*i) := by
  obtain ⟨l,hl,eq,_⟩ := h
  exact ⟨l,by simpa only [pool,final_list] using hl,eq⟩

end SevenSupportListChain14

/- SevenSupportShapes14 -/
namespace SevenSupportShapes14

/-- For four ordered marks with positive consecutive gaps, the ten unordered
pair sums have just these five possible pairwise equalities. -/
theorem four_gap_classification (r s t : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (h : 2 ≤ (if r = s then 1 else 0) + (if r = s+t then 1 else 0) +
        (if r = t then 1 else 0) + (if r+s = t then 1 else 0) +
        (if s = t then 1 else 0)) :
    (r = s ∧ s = t) ∨ (r = s ∧ t = 2*s) ∨ (r = 2*s ∧ s = t) := by
  split_ifs at h <;> omega

private def sumCount (s : List ℕ) : ℕ :=
  ((s.flatMap fun i => s.map (i + ·)).eraseDups).length

private def extend (s : List ℕ) : List (List ℕ) :=
  let largest := s.getLastD 0
  ((List.range (2*largest+1)).filter fun x =>
    decide (largest < x ∧ sumCount (s ++ [x]) ≤ 2*(s.length+1))).map fun x => s ++ [x]

/-- Enumerates each admissible integer extension after the four-point gap
classification. At each stage the new mark is at most twice the previous maximum. -/
theorem enumerate_extensions :
    ((([[0,1,2,3], [0,1,2,4], [0,2,3,4]] : List (List ℕ)).flatMap extend).flatMap
        extend).flatMap extend =
      [[0,1,2,3,4,5,6], [0,1,2,3,4,5,7], [0,2,3,4,5,6,7]] := by
  decide

end SevenSupportShapes14

/- FourGapCount14 -/
namespace FourGapCount14

def distinctCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if x ∈ xs then 0 else 1) + distinctCount xs

theorem distinctCount_card (xs : List ℕ) : distinctCount xs = xs.toFinset.card := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · have hx' : x ∈ xs.toFinset := by simpa using hx
      simp [distinctCount, hx, ih, Finset.insert_eq_of_mem hx']
    · have hx' : x ∉ xs.toFinset := by simpa using hx
      simp [distinctCount, hx, ih, Finset.card_insert_of_notMem hx', Nat.add_comm]

/-- The only five duplications possible among the ten pair sums of the
four marks 0,r,r+s,r+s+t. No three pairs share a sum. -/
theorem four_count (r s t : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    distinctCount [0, r, r+s, r+s+t, 2*r, 2*r+s, 2*r+s+t,
      2*r+2*s, 2*r+2*s+t, 2*r+2*s+2*t] +
      ((if r=s then 1 else 0) + (if r=s+t then 1 else 0) +
       (if r=t then 1 else 0) + (if r+s=t then 1 else 0) +
       (if s=t then 1 else 0)) = 10 := by
  simp (disch := omega) only [distinctCount, List.mem_cons, List.not_mem_nil, or_false,
    if_false, false_or, if_pos, if_neg]
  split_ifs <;> omega

end FourGapCount14

/- SevenSupportInitial14 -/
namespace SevenSupportInitial14

open SevenSupportPrefix14

def firstFour (r s t : ℕ) : Finset ℕ := {0,r,r+s,r+s+t}

theorem first_sum_card (r s t : ℕ) :
    (sums (firstFour r s t)).card =
    FourGapCount14.distinctCount [0,r,r+s,r+s+t,2*r,2*r+s,2*r+s+t,
      2*r+2*s,2*r+2*s+t,2*r+2*s+2*t] := by
  rw [FourGapCount14.distinctCount_card]
  congr 1
  ext x
  simp only [mem_sums, firstFour, Finset.mem_insert, Finset.mem_singleton, List.toFinset_cons,
    List.toFinset_nil, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    rcases hi with rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl <;> omega
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h <;> subst x
    · exact ⟨0,by omega,0,by omega,by omega⟩
    · exact ⟨0,by omega,r,by omega,by omega⟩
    · exact ⟨0,by omega,r+s,by omega,by omega⟩
    · exact ⟨0,by omega,r+s+t,by omega,by omega⟩
    · exact ⟨r,by omega,r,by omega,by omega⟩
    · exact ⟨r,by omega,r+s,by omega,by omega⟩
    · exact ⟨r,by omega,r+s+t,by omega,by omega⟩
    · exact ⟨r+s,by omega,r+s,by omega,by omega⟩
    · exact ⟨r+s,by omega,r+s+t,by omega,by omega⟩
    · exact ⟨r+s+t,by omega,r+s+t,by omega,by omega⟩

theorem initial_classification {r s t : ℕ} (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (bound : (sums (firstFour r s t)).card ≤ 8) :
    (r=s ∧ s=t) ∨ (r=s ∧ t=2*s) ∨ (r=2*s ∧ s=t) := by
  have count := FourGapCount14.four_count r s t hr hs ht
  rw [first_sum_card] at bound
  apply SevenSupportShapes14.four_gap_classification r s t hr hs ht
  omega

end SevenSupportInitial14

/- SevenSupportShapeClassification14 -/
namespace SevenSupportShapeClassification14

open SevenSupportPrefix14 SevenSupportInitial14 SevenSupportListChain14

private theorem initial_state {r s t : ℕ} (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (bound : (sums (firstFour r s t)).card≤8) :
    state 0 s (firstFour r s t) (r+s+t) := by
  rcases initial_classification hr hs ht bound with h | h | h
  · refine ⟨[0,1,2,3],by simp [pool],?_,?_⟩
    · ext x
      simp [firstFour] <;> omega
    · simp <;> omega
  · refine ⟨[0,1,2,4],by simp [pool],?_,?_⟩
    · ext x
      simp [firstFour] <;> omega
    · simp <;> omega
  · refine ⟨[0,2,3,4],by simp [pool],?_,?_⟩
    · ext x
      simp [firstFour] <;> omega
    · simp <;> omega

/-- All seven sorted marks, after subtracting the first mark. The
parameter s is the second gap, so the positive dilation is explicit. -/
theorem normalized_shapes {r s t x y z : ℕ} (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (hx : r+s+t<x) (hy : x<y) (hz : y<z)
    (bound : (sums (insert z (insert y (insert x (firstFour r s t))))).card≤14) :
    ∃ l ∈ ([[0,1,2,3,4,5,6],[0,1,2,3,4,5,7],[0,2,3,4,5,6,7]] : List (List ℕ)),
      insert z (insert y (insert x (firstFour r s t))) =
        l.toFinset.image (fun i => 0+s*i) := by
  let s4 := firstFour r s t
  let s5 := insert x s4
  let s6 := insert y s5
  have h4 : ∀ i ∈ s4, i≤r+s+t := by
    intro i hi
    simp [s4,firstFour] at hi
    omega
  have h5 : ∀ i ∈ s5, i≤x := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · omega
    · have := h4 i hi; omega
  have h6 : ∀ i ∈ s6, i≤y := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · omega
    · have := h5 i hi; omega
  have g4 := prefix_growth s4 (r+s+t) x (by simp [s4,firstFour]) h4 hx
  have g5 := prefix_growth s5 x y (Finset.mem_insert_self _ _) h5 hy
  have g6 := prefix_growth s6 y z (Finset.mem_insert_self _ _) h6 hz
  change (sums (insert z s6)).card ≤ 14 at bound
  change (sums s4).card+2 ≤ (sums s5).card at g4
  change (sums s5).card+2 ≤ (sums s6).card at g5
  have st4 := initial_state hr hs ht (by change (sums s4).card≤8; omega)
  have c4 : s4.card=4 := by
    change (insert 0 (insert r (insert (r+s) ({r+s+t} : Finset ℕ)))).card=4
    have h0 : 0 ∉ ({r,r+s,r+s+t} : Finset ℕ) := by simp; omega
    have h1 : r ∉ ({r+s,r+s+t} : Finset ℕ) := by simp; omega
    have h2 : r+s ∉ ({r+s+t} : Finset ℕ) := by simp; omega
    rw [Finset.card_insert_of_notMem h0,Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2,Finset.card_singleton]
  have c5 : s5.card=5 := by
    have nx : x ∉ s4 := fun H => (Nat.not_le_of_lt hx) (h4 x H)
    simpa [s5,Finset.card_insert_of_notMem nx] using c4
  have c6 : s6.card=6 := by
    have ny : y ∉ s5 := fun H => (Nat.not_le_of_lt hy) (h5 y H)
    simpa [s6,Finset.card_insert_of_notMem ny] using c5
  have st5 := extend_state (j:=0) (by decide) hs st4 hx (by
    change (sums s5).card≤2*(s4.card+1); omega)
  have st6 := extend_state (j:=1) (by decide) hs st5 hy (by
    change (sums s6).card≤2*(s5.card+1); omega)
  exact final_state (extend_state (j:=2) (by decide) hs st6 hz (by
    change (sums (insert z s6)).card≤2*(s6.card+1); omega))

end SevenSupportShapeClassification14

/- SevenSupportSeparation14 -/
namespace SevenSupportSeparation14

open A261593Weight OMA.S_oeis_a261593

/-- After grouping the terms with a common valuation slope and clearing
their common intercept, the coefficient is a polynomial in 2^t. -/
def blocks (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => a+2^t*blocks t as

theorem blocks_weight {t : ℕ} (as : List ℕ) (h : ∀ a ∈ as, a<2^t) :
    s2 (blocks t as)=(as.map s2).sum := by
  induction as with
  | nil => change s2 0=0; decide
  | cons a as ih =>
    have ha : a<2^t := h a (by simp)
    have hs : ∀ b ∈ as, b<2^t := fun b hb => h b (by simp [hb])
    simp only [blocks, List.map_cons, List.sum_cons, separated_weight ha, ih hs]

/-- For either ordering of the intercept groups, all disjoint-support
tails have exactly the endpoint weight. Apply this to the reversed
list on the negative tail. -/
theorem tail_stable {t R : ℕ} (as : List ℕ) (h : ∀ a ∈ as, a<2^R) (hr : R≤t) :
    s2 (blocks t as)=s2 (blocks R as) := by
  rw [blocks_weight as (fun a ha => lt_of_lt_of_le (h a ha)
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hr)),blocks_weight as h]

end SevenSupportSeparation14

/- SevenSupportPolynomialEval14 -/
namespace SevenSupportPolynomialEval14

open Polynomial A261593Polynomial A261593Weight SevenSupportSeparation14 OMA.S_oeis_a261593

def horner (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a+x*horner x l

theorem as_blocks (t : ℕ) (l : List ℕ) : horner (2^t) l=blocks t l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [horner,blocks,ih]

theorem member_bound {a : ℕ} {l : List ℕ} (h : a ∈ l) : a≤l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.sum_cons,List.mem_cons] at *
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-- A fixed block convolution, evaluated at sufficiently separated powers,
computes the project's polynomial digit weight after an affine change of degree. -/
theorem square_weight_table (P : ℕ[X]) (b d : ℕ) (hd : 0<d) (input output : List ℕ)
    (eval : ∀ t : ℕ, P.eval (2^t)=2^(t*b)*horner (2^(t*d)) input)
    (convolution : ∀ y : ℕ, (horner y input)^2=horner y output) :
    coefficientWeight (P^2)=(output.map s2).sum := by
  let t := (P^2).eval 1+output.sum+1
  have large : (P^2).eval 1 ≤ t := by dsimp [t]; omega
  have ts : output.sum<t := by dsimp [t]; omega
  have td : t≤t*d := by
    simpa using Nat.mul_le_mul_left t (show 1≤d by omega)
  have small : ∀ a ∈ output, a<2^(t*d) := by
    intro a ha
    have hs := member_bound ha
    have hp := Nat.lt_two_pow_self (n:=t*d)
    omega
  rw [←weight_eval (P^2) t large,Polynomial.eval_pow,eval,mul_pow,←pow_mul,
    weight_shift,convolution,as_blocks,blocks_weight output small]

theorem affine_eval (P : ℕ[X]) (S : Finset ℕ) (b d : ℕ) (hd : 0<d)
    (supp : P.support=S.image (fun i => b+d*i)) (t : ℕ) :
    P.eval (2^t)=2^(t*b)*(∑ i ∈ S, P.coeff (b+d*i)*(2^(t*d))^i) := by
  rw [Polynomial.eval_eq_sum]
  change (∑ i ∈ P.support, P.coeff i*(2^t)^i)=_
  rw [supp,Finset.sum_image,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [pow_add,pow_mul,pow_mul,pow_mul]
    ring
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)

end SevenSupportPolynomialEval14

/- SevenSupportMinimum14 -/
namespace SevenSupportMinimum14

open A261593Weight OMA.S_oeis_a261593

def tied (a b c : ℕ) : Prop :=
  (a=b ∧ a≤c) ∨ (a=c ∧ a≤b) ∨ (b=c ∧ b≤a)

/-- A triple with a unique minimum valuation cannot be a power of two. -/
private theorem unique_low {a b c A B C : ℕ} (oa : Odd A)
    (pB : 0<B) (pC : 0<C) (hab : a<b) (hac : a<c) :
    s2 (2^a*A+2^b*B+2^c*C) ≠ 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, b=a+(j+1) := ⟨b-a-1,by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, c=a+(k+1) := ⟨c-a-1,by omega⟩
  have eq : 2^a*A+2^(a+(j+1))*B+2^(a+(k+1))*C =
      2^a*(A+2*(2^j*B+2^k*C)) := by simp only [pow_add,pow_one]; ring
  rw [eq,weight_shift]
  obtain ⟨i,ei⟩ := oa
  have odd : Odd (A+2*(2^j*B+2^k*C)) := by
    exact ⟨i+2^j*B+2^k*C,by rw [ei]; ring⟩
  intro h
  have one := (odd_weight_one_iff odd).mp h
  have positive : 0<2^j*B := by positivity
  omega

theorem pure_triple {a b c A B C : ℕ} (oa : Odd A) (ob : Odd B) (oc : Odd C)
    (h : s2 (2^a*A+2^b*B+2^c*C)=1) : tied a b c := by
  have pa : 0<A := by have := Nat.odd_iff.mp oa; omega
  have pb : 0<B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0<C := by have := Nat.odd_iff.mp oc; omega
  have na : ¬(a<b ∧ a<c) := fun ⟨i,j⟩ => unique_low oa pb pc i j h
  have nb : ¬(b<a ∧ b<c) := fun ⟨i,j⟩ => unique_low ob pa pc i j (by simpa only [add_comm (2^b*B) (2^a*A)] using h)
  have nc : ¬(c<a ∧ c<b) := fun ⟨i,j⟩ => unique_low oc pa pb i j (by simpa only [add_assoc,add_left_comm,add_comm] using h)
  unfold tied
  omega

end SevenSupportMinimum14

/- SevenSupportMinimumCases14 -/
namespace SevenSupportMinimum14

theorem except2 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h3 h8
  unfold tied at h4 h5 h7
  rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> rcases h7 with h7 | h7 | h7 <;> omega

theorem except3 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h5 h8
  unfold tied at h4 h7
  rcases h4 with h4 | h4 | h4 <;> rcases h7 with h7 | h7 | h7 <;> omega

theorem except4 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h7 h9
  unfold tied at h5 h8
  rcases h5 with h5 | h5 | h5 <;> rcases h8 with h8 | h8 | h8 <;> omega

theorem except5 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h3 h8
  unfold tied at h4 h7
  rcases h4 with h4 | h4 | h4 <;> rcases h7 with h7 | h7 | h7 <;> omega

theorem except7 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h4 h9
  unfold tied at h5 h8
  rcases h5 with h5 | h5 | h5 <;> rcases h8 with h8 | h8 | h8 <;> omega

theorem except8 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h3 h5
  unfold tied at h4 h7
  rcases h4 with h4 | h4 | h4 <;> rcases h7 with h7 | h7 | h7 <;> omega

theorem except9 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h4 h7
  unfold tied at h5 h8
  rcases h5 with h5 | h5 | h5 <;> rcases h8 with h8 | h8 | h8 <;> omega

theorem except10 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1)) : False := by
  clear h4 h9
  unfold tied at h5 h7 h8
  rcases h5 with h5 | h5 | h5 <;> rcases h7 with h7 | h7 | h7 <;> rcases h8 with h8 | h8 | h8 <;> omega

end SevenSupportMinimum14

/- SevenSupportAPBudget14 -/
namespace SevenSupportAPBudget14

open A261593Weight OMA.S_oeis_a261593

def squareWeight (a0 a1 a2 a3 a4 a5 a6 : ℕ) : ℕ :=
  s2 (a0^2) +
  s2 (2*a0*a1) +
  s2 (2*a0*a2+a1^2) +
  s2 (2*a0*a3+2*a1*a2) +
  s2 (2*a0*a4+2*a1*a3+a2^2) +
  s2 (2*a0*a5+2*a1*a4+2*a2*a3) +
  s2 (2*a0*a6+2*a1*a5+2*a2*a4+a3^2) +
  s2 (2*a1*a6+2*a2*a5+2*a3*a4) +
  s2 (2*a2*a6+2*a3*a5+a4^2) +
  s2 (2*a3*a6+2*a4*a5) +
  s2 (2*a4*a6+a5^2) +
  s2 (2*a5*a6) +
  s2 (a6^2)

theorem endpoints {a0 a1 a2 a3 a4 a5 a6 : ℕ}
    (p0 : 0<a0) (p1 : 0<a1) (p2 : 0<a2) (p3 : 0<a3) (p4 : 0<a4) (p5 : 0<a5) (p6 : 0<a6)
    (output : squareWeight a0 a1 a2 a3 a4 a5 a6=14) :
    s2 a0=1 ∧ s2 a6=1 ∧ s2 a1+s2 a5≤3 := by
  unfold squareWeight at output
  have b0 : 1 ≤ s2 (a0^2) := weight_pos_of_pos (by positivity)
  have b1 : 1 ≤ s2 (2*a0*a1) := weight_pos_of_pos (by positivity)
  have b2 : 1 ≤ s2 (2*a0*a2+a1^2) := weight_pos_of_pos (by positivity)
  have b3 : 1 ≤ s2 (2*a0*a3+2*a1*a2) := weight_pos_of_pos (by positivity)
  have b4 : 1 ≤ s2 (2*a0*a4+2*a1*a3+a2^2) := weight_pos_of_pos (by positivity)
  have b5 : 1 ≤ s2 (2*a0*a5+2*a1*a4+2*a2*a3) := weight_pos_of_pos (by positivity)
  have b6 : 1 ≤ s2 (2*a0*a6+2*a1*a5+2*a2*a4+a3^2) := weight_pos_of_pos (by positivity)
  have b7 : 1 ≤ s2 (2*a1*a6+2*a2*a5+2*a3*a4) := weight_pos_of_pos (by positivity)
  have b8 : 1 ≤ s2 (2*a2*a6+2*a3*a5+a4^2) := weight_pos_of_pos (by positivity)
  have b9 : 1 ≤ s2 (2*a3*a6+2*a4*a5) := weight_pos_of_pos (by positivity)
  have b10 : 1 ≤ s2 (2*a4*a6+a5^2) := weight_pos_of_pos (by positivity)
  have b11 : 1 ≤ s2 (2*a5*a6) := weight_pos_of_pos (by positivity)
  have b12 : 1 ≤ s2 (a6^2) := weight_pos_of_pos (by positivity)
  have budget : s2 (a0^2)+s2 (2*a0*a1)+s2 (2*a5*a6)+s2 (a6^2) ≤ 5 := by omega
  rw [show ∀ a b : ℕ, 2*a*b=2*(a*b) by intros; ring,double_weight] at b1 b11
  simp only [show ∀ a b : ℕ, 2*a*b=2*(a*b) by intros; ring,double_weight,pow_two] at budget
  have end0 : s2 a0=1 := by
    by_contra h
    have hx := (weight_mul_one_iff a0 a0).mp
    have hy := (weight_mul_one_iff a0 a1).mp
    have nx : s2 (a0*a0)≠1 := fun hw => h (hx hw).1
    have ny : s2 (a0*a1)≠1 := fun hw => h (hy hw).1
    have hs : 0<s2 (a0*a0) := weight_pos_of_pos (by positivity)
    have ho : 0<s2 (a6*a6) := weight_pos_of_pos (by positivity)
    omega
  have end6 : s2 a6=1 := by
    by_contra h
    have hx := (weight_mul_one_iff a6 a6).mp
    have hy := (weight_mul_one_iff a5 a6).mp
    have nx : s2 (a6*a6)≠1 := fun hw => h (hx hw).1
    have ny : s2 (a5*a6)≠1 := fun hw => h (hy hw).2
    have hs : 0<s2 (a6*a6) := weight_pos_of_pos (by positivity)
    have ho : 0<s2 (a0*a0) := weight_pos_of_pos (by positivity)
    omega
  have w0 := weight_mul_of_one end0 a1
  have w6 := weight_mul_of_one end6 a5
  rw [mul_comm a6 a5] at w6
  have q0 := (weight_mul_one_iff a0 a0).mpr ⟨end0,end0⟩
  have q6 := (weight_mul_one_iff a6 a6).mpr ⟨end6,end6⟩
  exact ⟨end0,end6,by omega⟩

end SevenSupportAPBudget14

/- SevenSupportUniversalAP14 -/
namespace SevenSupportUniversalAP14

open A261593Weight OMA.S_oeis_a261593 SevenSupportMinimum14 SevenSupportAPBudget14

private theorem budget_contradiction {t0 t1 t2 t3 t4 t5 t6 w2 w3 w4 w5 w7 w8 w9 w10 : ℕ}
    (p2 : 1≤w2) (p3 : 1≤w3) (p4 : 1≤w4) (p5 : 1≤w5) (p7 : 1≤w7) (p8 : 1≤w8) (p9 : 1≤w9) (p10 : 1≤w10)
    (bound : w2+w3+w4+w5+w7+w8+w9+w10≤9)
    (l2 : w2=1 → (t0+t2+1)=(t1+t1))
    (l3 : w3=1 → (t0+t3+1)=(t1+t2+1))
    (l4 : w4=1 → tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (l5 : w5=1 → tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (l7 : w7=1 → tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (l8 : w8=1 → tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (l9 : w9=1 → (t3+t6+1)=(t4+t5+1))
    (l10 : w10=1 → (t4+t6+1)=(t5+t5)) : False := by
  by_cases n2 : 2≤w2
  · exact except2 (l3 (by omega)) (l4 (by omega)) (l5 (by omega)) (l7 (by omega)) (l8 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n3 : 2≤w3
  · exact except3 (l2 (by omega)) (l4 (by omega)) (l5 (by omega)) (l7 (by omega)) (l8 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n4 : 2≤w4
  · exact except4 (l2 (by omega)) (l3 (by omega)) (l5 (by omega)) (l7 (by omega)) (l8 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n5 : 2≤w5
  · exact except5 (l2 (by omega)) (l3 (by omega)) (l4 (by omega)) (l7 (by omega)) (l8 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n7 : 2≤w7
  · exact except7 (l2 (by omega)) (l3 (by omega)) (l4 (by omega)) (l5 (by omega)) (l8 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n8 : 2≤w8
  · exact except8 (l2 (by omega)) (l3 (by omega)) (l4 (by omega)) (l5 (by omega)) (l7 (by omega)) (l9 (by omega)) (l10 (by omega))
  by_cases n9 : 2≤w9
  · exact except9 (l2 (by omega)) (l3 (by omega)) (l4 (by omega)) (l5 (by omega)) (l7 (by omega)) (l8 (by omega)) (l10 (by omega))
  exact except10 (l2 (by omega)) (l3 (by omega)) (l4 (by omega)) (l5 (by omega)) (l7 (by omega)) (l8 (by omega)) (l9 (by omega))

theorem lower_bound {a0 a1 a2 a3 a4 a5 a6 : ℕ}
    (p0 : 0<a0) (p1 : 0<a1) (p2 : 0<a2) (p3 : 0<a3) (p4 : 0<a4) (p5 : 0<a5) (p6 : 0<a6) :
    15 ≤ squareWeight a0 a1 a2 a3 a4 a5 a6 := by
  by_contra! small
  unfold squareWeight at small
  have b0 : 1 ≤ s2 (a0^2) := weight_pos_of_pos (by positivity)
  have b1 : 1 ≤ s2 (2*a0*a1) := weight_pos_of_pos (by positivity)
  have b2 : 1 ≤ s2 (2*a0*a2+a1^2) := weight_pos_of_pos (by positivity)
  have b3 : 1 ≤ s2 (2*a0*a3+2*a1*a2) := weight_pos_of_pos (by positivity)
  have b4 : 1 ≤ s2 (2*a0*a4+2*a1*a3+a2^2) := weight_pos_of_pos (by positivity)
  have b5 : 1 ≤ s2 (2*a0*a5+2*a1*a4+2*a2*a3) := weight_pos_of_pos (by positivity)
  have b6 : 1 ≤ s2 (2*a0*a6+2*a1*a5+2*a2*a4+a3^2) := weight_pos_of_pos (by positivity)
  have b7 : 1 ≤ s2 (2*a1*a6+2*a2*a5+2*a3*a4) := weight_pos_of_pos (by positivity)
  have b8 : 1 ≤ s2 (2*a2*a6+2*a3*a5+a4^2) := weight_pos_of_pos (by positivity)
  have b9 : 1 ≤ s2 (2*a3*a6+2*a4*a5) := weight_pos_of_pos (by positivity)
  have b10 : 1 ≤ s2 (2*a4*a6+a5^2) := weight_pos_of_pos (by positivity)
  have b11 : 1 ≤ s2 (2*a5*a6) := weight_pos_of_pos (by positivity)
  have b12 : 1 ≤ s2 (a6^2) := weight_pos_of_pos (by positivity)
  have bound : s2 (2*a0*a2+a1^2)+s2 (2*a0*a3+2*a1*a2)+s2 (2*a0*a4+2*a1*a3+a2^2)+s2 (2*a0*a5+2*a1*a4+2*a2*a3)+s2 (2*a1*a6+2*a2*a5+2*a3*a4)+s2 (2*a2*a6+2*a3*a5+a4^2)+s2 (2*a3*a6+2*a4*a5)+s2 (2*a4*a6+a5^2)≤9 := by omega
  obtain ⟨t0,u0,o0,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p0)
  obtain ⟨t1,u1,o1,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p1)
  obtain ⟨t2,u2,o2,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p2)
  obtain ⟨t3,u3,o3,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p3)
  obtain ⟨t4,u4,o4,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p4)
  obtain ⟨t5,u5,o5,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p5)
  obtain ⟨t6,u6,o6,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p6)
  apply budget_contradiction (t0:=t0) (t1:=t1) (t2:=t2) (t3:=t3) (t4:=t4) (t5:=t5) (t6:=t6) b2 b3 b4 b5 b7 b8 b9 b10 bound
  · intro h
    have E : 2*(2^t0*u0)*(2^t2*u2)+(2^t1*u1)^2 = 2^(t0+t2+1)*(u0*u2)+2^(t1+t1)*(u1*u1) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact ((simple_sum_odd_parts (o0.mul o2) (o1.mul o1)).mp h).1
  · intro h
    have E : 2*(2^t0*u0)*(2^t3*u3)+2*(2^t1*u1)*(2^t2*u2) = 2^(t0+t3+1)*(u0*u3)+2^(t1+t2+1)*(u1*u2) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact ((simple_sum_odd_parts (o0.mul o3) (o1.mul o2)).mp h).1
  · intro h
    have E : 2*(2^t0*u0)*(2^t4*u4)+2*(2^t1*u1)*(2^t3*u3)+(2^t2*u2)^2 = 2^(t0+t4+1)*(u0*u4)+2^(t1+t3+1)*(u1*u3)+2^(t2+t2)*(u2*u2) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact pure_triple (o0.mul o4) (o1.mul o3) (o2.mul o2) h
  · intro h
    have E : 2*(2^t0*u0)*(2^t5*u5)+2*(2^t1*u1)*(2^t4*u4)+2*(2^t2*u2)*(2^t3*u3) = 2^(t0+t5+1)*(u0*u5)+2^(t1+t4+1)*(u1*u4)+2^(t2+t3+1)*(u2*u3) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact pure_triple (o0.mul o5) (o1.mul o4) (o2.mul o3) h
  · intro h
    have E : 2*(2^t1*u1)*(2^t6*u6)+2*(2^t2*u2)*(2^t5*u5)+2*(2^t3*u3)*(2^t4*u4) = 2^(t1+t6+1)*(u1*u6)+2^(t2+t5+1)*(u2*u5)+2^(t3+t4+1)*(u3*u4) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact pure_triple (o1.mul o6) (o2.mul o5) (o3.mul o4) h
  · intro h
    have E : 2*(2^t2*u2)*(2^t6*u6)+2*(2^t3*u3)*(2^t5*u5)+(2^t4*u4)^2 = 2^(t2+t6+1)*(u2*u6)+2^(t3+t5+1)*(u3*u5)+2^(t4+t4)*(u4*u4) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact pure_triple (o2.mul o6) (o3.mul o5) (o4.mul o4) h
  · intro h
    have E : 2*(2^t3*u3)*(2^t6*u6)+2*(2^t4*u4)*(2^t5*u5) = 2^(t3+t6+1)*(u3*u6)+2^(t4+t5+1)*(u4*u5) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact ((simple_sum_odd_parts (o3.mul o6) (o4.mul o5)).mp h).1
  · intro h
    have E : 2*(2^t4*u4)*(2^t6*u6)+(2^t5*u5)^2 = 2^(t4+t6+1)*(u4*u6)+2^(t5+t5)*(u5*u5) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h
    exact ((simple_sum_odd_parts (o4.mul o6) (o5.mul o5)).mp h).1

end SevenSupportUniversalAP14

/- SevenSupportUniversalHole14 -/
namespace SevenSupportUniversalHole14

open SevenSupportMinimum14 A261593Weight OMA.S_oeis_a261593

private theorem incompatible {t0 t1 t2 t3 t4 t5 t7 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h8 : tied (t1+t7+1) (t3+t5+1) (t4+t4))
    (h10 : (t3+t7+1)=(t5+t5)) : False := by
  unfold tied at h4 h8
  rcases h4 with h4 | h4 | h4 <;> rcases h8 with h8 | h8 | h8 <;> omega

def squareWeight (a0 a1 a2 a3 a4 a5 a7 : ℕ) : ℕ :=
  s2 (a0^2) +
  s2 (2*a0*a1) +
  s2 (2*a0*a2+a1^2) +
  s2 (2*a0*a3+2*a1*a2) +
  s2 (2*a0*a4+2*a1*a3+a2^2) +
  s2 (2*a0*a5+2*a1*a4+2*a2*a3) +
  s2 (2*a1*a5+2*a2*a4+a3^2) +
  s2 (2*a0*a7+2*a2*a5+2*a3*a4) +
  s2 (2*a1*a7+2*a3*a5+a4^2) +
  s2 (2*a2*a7+2*a4*a5) +
  s2 (2*a3*a7+a5^2) +
  s2 (2*a4*a7) +
  s2 (2*a5*a7) +
  s2 (a7^2)

theorem lower_bound {a0 a1 a2 a3 a4 a5 a7 : ℕ}
    (p0 : 0<a0) (p1 : 0<a1) (p2 : 0<a2) (p3 : 0<a3) (p4 : 0<a4) (p5 : 0<a5) (p7 : 0<a7) :
    15 ≤ squareWeight a0 a1 a2 a3 a4 a5 a7 := by
  by_contra! small
  unfold squareWeight at small
  have b0 : 1 ≤ s2 (a0^2) := weight_pos_of_pos (by positivity)
  have b1 : 1 ≤ s2 (2*a0*a1) := weight_pos_of_pos (by positivity)
  have b2 : 1 ≤ s2 (2*a0*a2+a1^2) := weight_pos_of_pos (by positivity)
  have b3 : 1 ≤ s2 (2*a0*a3+2*a1*a2) := weight_pos_of_pos (by positivity)
  have b4 : 1 ≤ s2 (2*a0*a4+2*a1*a3+a2^2) := weight_pos_of_pos (by positivity)
  have b5 : 1 ≤ s2 (2*a0*a5+2*a1*a4+2*a2*a3) := weight_pos_of_pos (by positivity)
  have b6 : 1 ≤ s2 (2*a1*a5+2*a2*a4+a3^2) := weight_pos_of_pos (by positivity)
  have b7 : 1 ≤ s2 (2*a0*a7+2*a2*a5+2*a3*a4) := weight_pos_of_pos (by positivity)
  have b8 : 1 ≤ s2 (2*a1*a7+2*a3*a5+a4^2) := weight_pos_of_pos (by positivity)
  have b9 : 1 ≤ s2 (2*a2*a7+2*a4*a5) := weight_pos_of_pos (by positivity)
  have b10 : 1 ≤ s2 (2*a3*a7+a5^2) := weight_pos_of_pos (by positivity)
  have b11 : 1 ≤ s2 (2*a4*a7) := weight_pos_of_pos (by positivity)
  have b12 : 1 ≤ s2 (2*a5*a7) := weight_pos_of_pos (by positivity)
  have b14 : 1 ≤ s2 (a7^2) := weight_pos_of_pos (by positivity)
  have h2 : s2 (2*a0*a2+a1^2)=1 := by omega
  have h3 : s2 (2*a0*a3+2*a1*a2)=1 := by omega
  have h4 : s2 (2*a0*a4+2*a1*a3+a2^2)=1 := by omega
  have h8 : s2 (2*a1*a7+2*a3*a5+a4^2)=1 := by omega
  have h10 : s2 (2*a3*a7+a5^2)=1 := by omega
  obtain ⟨t0,u0,o0,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p0)
  obtain ⟨t1,u1,o1,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p1)
  obtain ⟨t2,u2,o2,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p2)
  obtain ⟨t3,u3,o3,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p3)
  obtain ⟨t4,u4,o4,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p4)
  obtain ⟨t5,u5,o5,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p5)
  obtain ⟨t7,u7,o7,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt p7)
  apply incompatible (t0:=t0) (t1:=t1) (t2:=t2) (t3:=t3) (t4:=t4) (t5:=t5) (t7:=t7)
  · have E : 2*(2^t0*u0)*(2^t2*u2)+(2^t1*u1)^2 = 2^(t0+t2+1)*(u0*u2)+2^(t1+t1)*(u1*u1) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h2
    exact ((simple_sum_odd_parts (o0.mul o2) (o1.mul o1)).mp h2).1
  · have E : 2*(2^t0*u0)*(2^t3*u3)+2*(2^t1*u1)*(2^t2*u2) = 2^(t0+t3+1)*(u0*u3)+2^(t1+t2+1)*(u1*u2) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h3
    exact ((simple_sum_odd_parts (o0.mul o3) (o1.mul o2)).mp h3).1
  · have E : 2*(2^t0*u0)*(2^t4*u4)+2*(2^t1*u1)*(2^t3*u3)+(2^t2*u2)^2 = 2^(t0+t4+1)*(u0*u4)+2^(t1+t3+1)*(u1*u3)+2^(t2+t2)*(u2*u2) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h4
    exact pure_triple (o0.mul o4) (o1.mul o3) (o2.mul o2) h4
  · have E : 2*(2^t1*u1)*(2^t7*u7)+2*(2^t3*u3)*(2^t5*u5)+(2^t4*u4)^2 = 2^(t1+t7+1)*(u1*u7)+2^(t3+t5+1)*(u3*u5)+2^(t4+t4)*(u4*u4) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h8
    exact pure_triple (o1.mul o7) (o3.mul o5) (o4.mul o4) h8
  · have E : 2*(2^t3*u3)*(2^t7*u7)+(2^t5*u5)^2 = 2^(t3+t7+1)*(u3*u7)+2^(t5+t5)*(u5*u5) := by
      simp only [pow_add,pow_one,pow_two]; ring
    rw [E] at h10
    exact ((simple_sum_odd_parts (o3.mul o7) (o5.mul o5)).mp h10).1

end SevenSupportUniversalHole14

/- SevenSupportPolynomialCases14 -/
namespace SevenSupportPolynomialCases14
open Polynomial A261593Polynomial A261593Weight SevenSupportPolynomialEval14 OMA.S_oeis_a261593

private theorem eval_ap (f : ℕ → ℕ) (y : ℕ) :
    (∑ i ∈ ([0, 1, 2, 3, 4, 5, 6] : List ℕ).toFinset, f i*y^i) = horner y [f 0,f 1,f 2,f 3,f 4,f 5,f 6] := by
  norm_num [horner,Finset.sum_insert]
  ring

private theorem conv_ap (a0 a1 a2 a3 a4 a5 a6 y : ℕ) :
    (horner y [a0,a1,a2,a3,a4,a5,a6])^2 = horner y [a0^2,2*a0*a1,2*a0*a2+a1^2,2*a0*a3+2*a1*a2,2*a0*a4+2*a1*a3+a2^2,2*a0*a5+2*a1*a4+2*a2*a3,2*a0*a6+2*a1*a5+2*a2*a4+a3^2,2*a1*a6+2*a2*a5+2*a3*a4,2*a2*a6+2*a3*a5+a4^2,2*a3*a6+2*a4*a5,2*a4*a6+a5^2,2*a5*a6,a6^2] := by
  simp only [horner]
  ring

set_option maxHeartbeats 1000000 in
private theorem table_ap (a0 a1 a2 a3 a4 a5 a6 : ℕ) (p0 : 0<a0) (p1 : 0<a1) (p2 : 0<a2) (p3 : 0<a3) (p4 : 0<a4) (p5 : 0<a5) (p6 : 0<a6) :
    15 ≤ ([a0^2,2*a0*a1,2*a0*a2+a1^2,2*a0*a3+2*a1*a2,2*a0*a4+2*a1*a3+a2^2,2*a0*a5+2*a1*a4+2*a2*a3,2*a0*a6+2*a1*a5+2*a2*a4+a3^2,2*a1*a6+2*a2*a5+2*a3*a4,2*a2*a6+2*a3*a5+a4^2,2*a3*a6+2*a4*a5,2*a4*a6+a5^2,2*a5*a6,a6^2].map s2).sum := by
  have H := SevenSupportUniversalAP14.lower_bound p0 p1 p2 p3 p4 p5 p6
  simpa only [SevenSupportAPBudget14.squareWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    show s2 0=0 by decide,Nat.add_zero,Nat.zero_add,Nat.add_assoc] using H

theorem ap (P : ℕ[X]) (b d : ℕ) (hd : 0<d)
    (supp : P.support=([0, 1, 2, 3, 4, 5, 6] : List ℕ).toFinset.image (fun i => b+d*i)) :
    15 ≤ coefficientWeight (P^2) := by
  let f : ℕ → ℕ := fun i => P.coeff (b+d*i)
  let a0 := f 0
  let a1 := f 1
  let a2 := f 2
  let a3 := f 3
  let a4 := f 4
  let a5 := f 5
  let a6 := f 6
  have hp (i : ℕ) (hi : i ∈ ([0, 1, 2, 3, 4, 5, 6] : List ℕ).toFinset) : 0<f i := by
    apply Nat.pos_of_ne_zero
    apply Polynomial.mem_support_iff.mp
    rw [supp]
    exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have eval (t : ℕ) : P.eval (2^t)=2^(t*b)*horner (2^(t*d)) [a0,a1,a2,a3,a4,a5,a6] := by
    exact (affine_eval P _ b d hd supp t).trans (congrArg (2^(t*b)*·) (eval_ap f _))
  have E := square_weight_table P b d hd _ _ eval (conv_ap a0 a1 a2 a3 a4 a5 a6)
  rw [E]
  exact table_ap a0 a1 a2 a3 a4 a5 a6 (hp 0 (by decide)) (hp 1 (by decide)) (hp 2 (by decide)) (hp 3 (by decide)) (hp 4 (by decide)) (hp 5 (by decide)) (hp 6 (by decide))

private theorem eval_hole (f : ℕ → ℕ) (y : ℕ) :
    (∑ i ∈ ([0, 1, 2, 3, 4, 5, 7] : List ℕ).toFinset, f i*y^i) = horner y [f 0,f 1,f 2,f 3,f 4,f 5,0,f 7] := by
  norm_num [horner,Finset.sum_insert]
  ring

private theorem conv_hole (a0 a1 a2 a3 a4 a5 a7 y : ℕ) :
    (horner y [a0,a1,a2,a3,a4,a5,0,a7])^2 = horner y [a0^2,2*a0*a1,2*a0*a2+a1^2,2*a0*a3+2*a1*a2,2*a0*a4+2*a1*a3+a2^2,2*a0*a5+2*a1*a4+2*a2*a3,2*a1*a5+2*a2*a4+a3^2,2*a0*a7+2*a2*a5+2*a3*a4,2*a1*a7+2*a3*a5+a4^2,2*a2*a7+2*a4*a5,2*a3*a7+a5^2,2*a4*a7,2*a5*a7,0,a7^2] := by
  simp only [horner]
  ring

set_option maxHeartbeats 1000000 in
private theorem table_hole (a0 a1 a2 a3 a4 a5 a7 : ℕ) (p0 : 0<a0) (p1 : 0<a1) (p2 : 0<a2) (p3 : 0<a3) (p4 : 0<a4) (p5 : 0<a5) (p7 : 0<a7) :
    15 ≤ ([a0^2,2*a0*a1,2*a0*a2+a1^2,2*a0*a3+2*a1*a2,2*a0*a4+2*a1*a3+a2^2,2*a0*a5+2*a1*a4+2*a2*a3,2*a1*a5+2*a2*a4+a3^2,2*a0*a7+2*a2*a5+2*a3*a4,2*a1*a7+2*a3*a5+a4^2,2*a2*a7+2*a4*a5,2*a3*a7+a5^2,2*a4*a7,2*a5*a7,0,a7^2].map s2).sum := by
  have H := SevenSupportUniversalHole14.lower_bound p0 p1 p2 p3 p4 p5 p7
  simpa only [SevenSupportUniversalHole14.squareWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    show s2 0=0 by decide,Nat.add_zero,Nat.zero_add,Nat.add_assoc] using H

theorem hole (P : ℕ[X]) (b d : ℕ) (hd : 0<d)
    (supp : P.support=([0, 1, 2, 3, 4, 5, 7] : List ℕ).toFinset.image (fun i => b+d*i)) :
    15 ≤ coefficientWeight (P^2) := by
  let f : ℕ → ℕ := fun i => P.coeff (b+d*i)
  let a0 := f 0
  let a1 := f 1
  let a2 := f 2
  let a3 := f 3
  let a4 := f 4
  let a5 := f 5
  let a7 := f 7
  have hp (i : ℕ) (hi : i ∈ ([0, 1, 2, 3, 4, 5, 7] : List ℕ).toFinset) : 0<f i := by
    apply Nat.pos_of_ne_zero
    apply Polynomial.mem_support_iff.mp
    rw [supp]
    exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have eval (t : ℕ) : P.eval (2^t)=2^(t*b)*horner (2^(t*d)) [a0,a1,a2,a3,a4,a5,0,a7] := by
    exact (affine_eval P _ b d hd supp t).trans (congrArg (2^(t*b)*·) (eval_hole f _))
  have E := square_weight_table P b d hd _ _ eval (conv_hole a0 a1 a2 a3 a4 a5 a7)
  rw [E]
  exact table_hole a0 a1 a2 a3 a4 a5 a7 (hp 0 (by decide)) (hp 1 (by decide)) (hp 2 (by decide)) (hp 3 (by decide)) (hp 4 (by decide)) (hp 5 (by decide)) (hp 7 (by decide))

private theorem eval_mirror (f : ℕ → ℕ) (y : ℕ) :
    (∑ i ∈ ([0, 2, 3, 4, 5, 6, 7] : List ℕ).toFinset, f i*y^i) = horner y [f 0,0,f 2,f 3,f 4,f 5,f 6,f 7] := by
  norm_num [horner,Finset.sum_insert]
  ring

private theorem conv_mirror (a0 a2 a3 a4 a5 a6 a7 y : ℕ) :
    (horner y [a0,0,a2,a3,a4,a5,a6,a7])^2 = horner y [a0^2,0,2*a0*a2,2*a0*a3,2*a0*a4+a2^2,2*a0*a5+2*a2*a3,2*a0*a6+2*a2*a4+a3^2,2*a0*a7+2*a2*a5+2*a3*a4,2*a2*a6+2*a3*a5+a4^2,2*a2*a7+2*a3*a6+2*a4*a5,2*a3*a7+2*a4*a6+a5^2,2*a4*a7+2*a5*a6,2*a5*a7+a6^2,2*a6*a7,a7^2] := by
  simp only [horner]
  ring

set_option maxHeartbeats 1000000 in
private theorem table_mirror (a0 a2 a3 a4 a5 a6 a7 : ℕ) (p0 : 0<a0) (p2 : 0<a2) (p3 : 0<a3) (p4 : 0<a4) (p5 : 0<a5) (p6 : 0<a6) (p7 : 0<a7) :
    15 ≤ ([a0^2,0,2*a0*a2,2*a0*a3,2*a0*a4+a2^2,2*a0*a5+2*a2*a3,2*a0*a6+2*a2*a4+a3^2,2*a0*a7+2*a2*a5+2*a3*a4,2*a2*a6+2*a3*a5+a4^2,2*a2*a7+2*a3*a6+2*a4*a5,2*a3*a7+2*a4*a6+a5^2,2*a4*a7+2*a5*a6,2*a5*a7+a6^2,2*a6*a7,a7^2].map s2).sum := by
  have H := SevenSupportUniversalHole14.lower_bound p7 p6 p5 p4 p3 p2 p0
  simpa only [SevenSupportUniversalHole14.squareWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    show s2 0=0 by decide,Nat.add_zero,Nat.zero_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H

theorem mirror (P : ℕ[X]) (b d : ℕ) (hd : 0<d)
    (supp : P.support=([0, 2, 3, 4, 5, 6, 7] : List ℕ).toFinset.image (fun i => b+d*i)) :
    15 ≤ coefficientWeight (P^2) := by
  let f : ℕ → ℕ := fun i => P.coeff (b+d*i)
  let a0 := f 0
  let a2 := f 2
  let a3 := f 3
  let a4 := f 4
  let a5 := f 5
  let a6 := f 6
  let a7 := f 7
  have hp (i : ℕ) (hi : i ∈ ([0, 2, 3, 4, 5, 6, 7] : List ℕ).toFinset) : 0<f i := by
    apply Nat.pos_of_ne_zero
    apply Polynomial.mem_support_iff.mp
    rw [supp]
    exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have eval (t : ℕ) : P.eval (2^t)=2^(t*b)*horner (2^(t*d)) [a0,0,a2,a3,a4,a5,a6,a7] := by
    exact (affine_eval P _ b d hd supp t).trans (congrArg (2^(t*b)*·) (eval_mirror f _))
  have E := square_weight_table P b d hd _ _ eval (conv_mirror a0 a2 a3 a4 a5 a6 a7)
  rw [E]
  exact table_mirror a0 a2 a3 a4 a5 a6 a7 (hp 0 (by decide)) (hp 2 (by decide)) (hp 3 (by decide)) (hp 4 (by decide)) (hp 5 (by decide)) (hp 6 (by decide)) (hp 7 (by decide))

end SevenSupportPolynomialCases14

/- SevenSupportCardinality14 -/
namespace SevenSupportCardinality14

open Polynomial A261593Polynomial SevenSupportPrefix14 SevenSupportInitial14
open SevenSupportShapeClassification14 SevenSupportAffine14 SevenSupportPolynomialCases14
open scoped Pointwise

private theorem ordered_seven (S : Finset ℕ) (h : S.card=7) :
    ∃ a b c d e f g : ℕ, a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g ∧
      S={a,b,c,d,e,f,g} := by
  let u := S.orderEmbOfFin h
  refine ⟨u 0,u 1,u 2,u 3,u 4,u 5,u 6,u.strictMono (by decide),u.strictMono (by decide),
    u.strictMono (by decide),u.strictMono (by decide),u.strictMono (by decide),
    u.strictMono (by decide),?_⟩
  have U : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide
  calc S = Finset.univ.image u := (S.image_orderEmbOfFin_univ h).symm
       _ = _ := by rw [U]; simp

/-- Seven nonzero coefficients in a polynomial over ℕ force at least
fifteen binary ones among the coefficients of its square. -/
theorem square_weight_of_card_seven (P : ℕ[X]) (h : P.support.card=7) :
    15 ≤ coefficientWeight (P^2) := by
  by_contra! low
  obtain ⟨a,b,c,d,e,f,g,ab,bc,cd,de,ef,fg,shape⟩ := ordered_seven P.support h
  let r := b-a
  let s := c-b
  let t := d-c
  let x := e-a
  let y := f-a
  let z := g-a
  let F := insert z (insert y (insert x (firstFour r s t)))
  have sr : 0<r := by dsimp [r]; omega
  have ss : 0<s := by dsimp [s]; omega
  have st : 0<t := by dsimp [t]; omega
  have sx : r+s+t<x := by dsimp [r,s,t,x]; omega
  have sy : x<y := by dsimp [x,y]; omega
  have sz : y<z := by dsimp [y,z]; omega
  have phys : P.support=F.image (fun i => a+1*i) := by
    rw [shape]
    ext i
    simp [F,firstFour,r,s,t,x,y,z]
    omega
  have square : sums P.support=(P^2).support := by
    rw [square_support]
    ext i
    rw [mem_sums,Finset.mem_add]
  have weight := subset_weight_bound (P^2) (P^2).support (fun i hi => hi)
  change (P^2).support.card ≤ coefficientWeight (P^2) at weight
  have size := affine_card F a 1 (by decide)
  rw [←phys,square] at size
  obtain ⟨l,hl,H⟩ := normalized_shapes sr ss st sx sy sz (by
    change (sums F).card ≤ 14; omega)
  change F=l.toFinset.image (fun i => 0+s*i) at H
  have actual : P.support=l.toFinset.image (fun i => a+s*i) := by
    rw [phys,H,Finset.image_image]
    simp [Function.comp_def]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact (Nat.not_lt_of_le (ap P a s ss actual)) low
  · exact (Nat.not_lt_of_le (hole P a s ss actual)) low
  · exact (Nat.not_lt_of_le (mirror P a s ss actual)) low

end SevenSupportCardinality14

#print axioms SevenSupportCardinality14.square_weight_of_card_seven
