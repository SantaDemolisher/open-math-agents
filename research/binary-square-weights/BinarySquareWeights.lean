import Mathlib
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.WellQuasiOrder

namespace OMA.S_oeis_a261593
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum
end OMA.S_oeis_a261593

section

/-! A pair satisfying the two-block weight equation generates infinitely many original inputs. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem separated_weight {x y t : ℕ} (hx : x<2^t) :
    s2 (x+2^t*y)=s2 x+s2 y := by
  by_cases hy : y=0
  · simp [hy,s2]
  have hl := (Nat.digits_length_le_iff (by decide : 1<2) x).2 hx
  have H := Nat.digits_append_zeroes_append_digits (b:=2) (n:=x) (m:=y)
    (k:=t-(Nat.digits 2 x).length) (by decide) (Nat.pos_of_ne_zero hy)
  rw [show (Nat.digits 2 x).length+(t-(Nat.digits 2 x).length)=t by omega] at H
  unfold s2
  rw [←H]
  simp

theorem double_weight (x : ℕ) : s2 (2*x)=s2 x := by
  by_cases hx : x=0
  · simp [hx]
  unfold s2
  rw [Nat.digits_base_mul (by decide : 1<2) (Nat.pos_of_ne_zero hx),List.sum_cons,zero_add]

theorem separated_square {a b t : ℕ} (ha : a^2<2^t) (hc : 2*a*b<2^t) :
    s2 ((a+2^t*b)^2)=s2 (a^2)+s2 (a*b)+s2 (b^2) := by
  rw [show (a+2^t*b)^2=a^2+2^t*(2*a*b+2^t*b^2) by ring]
  rw [separated_weight ha,separated_weight hc,show 2*a*b=2*(a*b) by ring,double_weight]
  omega

theorem pair_implies_infinite {a b k : ℕ} (ha : Odd a) (hb : 0<b)
    (hin : s2 a+s2 b=k) (hout : s2 (a^2)+s2 (a*b)+s2 (b^2)=k) :
    {n : ℕ | Odd n ∧ s2 n=k ∧ s2 (n^2)=k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  let q := N+a+a^2+2*a*b
  let t := q+1
  have ht : t<2^t := Nat.lt_two_pow_self
  have h₁ : a<2^t := by dsimp [t,q] at *; omega
  have h₂ : a^2<2^t := by dsimp [t,q] at *; omega
  have h₃ : 2*a*b<2^t := by dsimp [t,q] at *; omega
  have hn : N<2^t := by dsimp [t,q] at *; omega
  have hmul := Nat.mul_le_mul_left (2^t) (show 1≤b by omega)
  refine ⟨a+2^t*b,⟨?_,(separated_weight h₁).trans hin,(separated_square h₂ h₃).trans hout⟩,by omega⟩
  obtain ⟨m,hm⟩ := ha
  refine ⟨m+2^q*b,?_⟩
  rw [hm,show t=q+1 from rfl,pow_succ]
  ring

theorem weight_twelve_infinite : {n : ℕ | Odd n ∧ s2 n=12 ∧ s2 (n^2)=12}.Infinite :=
  pair_implies_infinite (a:=111) (b:=111) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end A261593Weight

end

section

/-! Binary addition, multiplication and complement estimates on the project digit sum. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem half_weight (n : ℕ) : s2 n=n%2+s2 (n/2) := by
  by_cases hn : n=0
  · subst n; decide
  · unfold s2
    rw [Nat.digits_def' (by decide : 1<2) (Nat.pos_of_ne_zero hn),List.sum_cons]

theorem weight_succ_le (n : ℕ) : s2 (n+1) ≤ s2 n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n; decide
    have I := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
    have H := half_weight n
    have K := half_weight (n+1)
    by_cases E : n%2=0
    · rw [show (n+1)/2=n/2 by omega] at K
      omega
    · rw [show (n+1)/2=n/2+1 by omega] at K
      omega

theorem weight_add_le (a b : ℕ) : s2 (a+b) ≤ s2 a+s2 b := by
  generalize hs : a+b=s
  induction s using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    by_cases hz : s=0
    · obtain rfl : a=0 := by omega
      obtain rfl : b=0 := by omega
      subst s; decide
    have hm : a/2+b/2<s := by omega
    have I := ih (a/2+b/2) hm (a/2) (b/2) rfl
    have H := half_weight a
    have K := half_weight b
    have R := half_weight s
    have C := weight_succ_le (a/2+b/2)
    by_cases E : 2≤a%2+b%2
    · rw [show s/2=a/2+b/2+1 by omega] at R
      omega
    · rw [show s/2=a/2+b/2 by omega] at R
      omega

theorem weight_mul_le (a b : ℕ) : s2 (a*b) ≤ s2 a*s2 b := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hz : a=0
    · subst a; simp [show s2 0=0 by decide]
    have I := ih (a/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))
    have H := half_weight a
    by_cases E : a%2=0
    · have he : a*b=2*((a/2)*b) := by
        calc a*b = (2*(a/2))*b := by exact congrArg (·*b) (by omega)
             _ = _ := by ring
      rw [he,double_weight, H,E,zero_add]
      exact I
    · have he : a*b=2*((a/2)*b)+b := by
        calc a*b = (2*(a/2)+1)*b := by exact congrArg (·*b) (by omega)
             _ = _ := by ring
      have Q := weight_add_le (2*((a/2)*b)) b
      rw [double_weight] at Q
      rw [he,H,show a%2=1 by omega,add_mul,one_mul]
      omega

theorem weight_complement {x t : ℕ} (hx : x<2^t) :
    s2 (2^t-1-x)+s2 x=t := by
  induction t generalizing x with
  | zero =>
    obtain rfl : x=0 := by simpa using hx
    decide
  | succ t ih =>
    have hp : 0<(2:ℕ)^t := by positivity
    have H : s2 1=1 := by decide
    rw [pow_succ] at hx ⊢
    by_cases h : x<2^t
    · have E : 2^t*2-1-x=(2^t-1-x)+2^t*1 := by omega
      rw [E,separated_weight (show 2^t-1-x<2^t by omega),H]
      have I := ih h
      omega
    · let y := x-2^t
      have hy : y<2^t := by dsimp [y]; omega
      have E : x=y+2^t*1 := by dsimp [y]; omega
      have F : 2^t*2-1-x=2^t-1-y := by dsimp [y]; omega
      have I := ih hy
      rw [F,E,separated_weight hy,H]
      omega

theorem complement_weight_equation {a u t : ℕ} (hu : 0<u) (he : a+u=2^t) :
    s2 a+s2 (u-1)=t := by
  have H := weight_complement (show u-1<2^t by omega)
  rwa [show 2^t-1-(u-1)=a by omega] at H

theorem weight_pred_of_odd {u : ℕ} (hu : Odd u) : s2 (u-1)+1=s2 u := by
  have hm := Nat.odd_iff.mp hu
  have H := half_weight u
  have K := half_weight (u-1)
  rw [show (u-1)/2=u/2 by omega] at K
  omega

end A261593Weight

end

section

/-! A finite labelled binary carry forest certifies the digit sum of a power sum. -/

namespace A261593Carry

open OMA.S_oeis_a261593 A261593Weight

theorem weight_bit_indices (n : ℕ) : s2 n=n.bitIndices.length := by
  induction n using Nat.binaryRec with
  | zero => decide
  | bit b n ih =>
    cases b
    · simpa [Nat.bit_false,double_weight] using ih
    · rw [Nat.bit_true,Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
      change s2 (2*n+1)=n.bitIndices.length+1
      have H := half_weight (2*n+1)
      rw [show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega,ih] at H
      omega

theorem weight_of_distinct_powers (L : List ℕ) (hL : L.Nodup) :
    s2 ((L.map fun i => 2^i).sum)=L.length := by
  let v : ℕ := (L.map fun i => 2^i).sum
  have E : ∑ i ∈ L.toFinset, 2^i=v := List.sum_toFinset _ hL
  have Q := Finset.toFinset_bitIndices_sum_two_pow L.toFinset
  rw [E] at Q
  calc
    s2 v = v.bitIndices.length := weight_bit_indices v
    _ = v.bitIndices.toFinset.card := (List.toFinset_card_of_nodup Nat.bitIndices_nodup).symm
    _ = L.toFinset.card := congrArg Finset.card Q
    _ = L.length := List.toFinset_card_of_nodup hL

inductive Tree (ι : Type*) where
  | leaf (index : ι)
  | join (left right : Tree ι)
  deriving DecidableEq

namespace Tree

variable {ι : Type*}

def labels : Tree ι → List ι
  | leaf i => [i]
  | join a b => a.labels++b.labels

def exponent (E : ι→ℕ) : Tree ι → ℕ
  | leaf i => E i
  | join a _ => a.exponent E+1

def valid (E : ι→ℕ) : Tree ι → Prop
  | leaf _ => True
  | join a b => a.valid E ∧ b.valid E ∧ a.exponent E=b.exponent E

theorem sum_value (E : ι→ℕ) (t : Tree ι) (ht : t.valid E) :
    (t.labels.map fun i => (2:ℕ)^(E i)).sum=2^(t.exponent E) := by
  induction t with
  | leaf x => simp [labels,exponent]
  | join a b ia ib =>
    obtain ⟨ha,hb,he⟩ := ht
    simp only [labels,List.map_append,List.sum_append,ia ha,ib hb,exponent,pow_succ]
    rw [←he]
    omega

end Tree

variable {ι : Type*}

private theorem A261593CarryForest_distinct_or_split {α : Type*} (f : α→ℕ) (L : List α)
    (h : ¬(L.map f).Nodup) :
    ∃ a b tail, L.Perm (a::b::tail) ∧ f a=f b := by
  classical
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    by_cases H : f x∈xs.map f
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp H
      exact ⟨x,y,xs.erase y,(List.perm_cons_erase hy).cons x,he.symm⟩
    · have hd : ¬(xs.map f).Nodup := fun hn => h (List.nodup_cons.mpr ⟨H,hn⟩)
      obtain ⟨a,b,L,hp,he⟩ := ih hd
      refine ⟨a,b,x::L,(hp.cons x).trans ?_,he⟩
      exact (List.Perm.swap a x (b::L)).trans ((List.Perm.swap b x L).cons a)

private theorem A261593CarryForest_normalize (E : ι→ℕ) (ts : List (Tree ι)) (ht : ∀ t∈ts, t.valid E) :
    ∃ us : List (Tree ι), (us.flatMap Tree.labels).Perm (ts.flatMap Tree.labels) ∧
      (∀ t∈us, t.valid E) ∧ (us.map (Tree.exponent E)).Nodup := by
  generalize H : ts.length=n
  induction n using Nat.strong_induction_on generalizing ts with
  | h n ih =>
    by_cases hn : (ts.map (Tree.exponent E)).Nodup
    · exact ⟨ts,List.Perm.refl _,ht,hn⟩
    obtain ⟨a,b,tail,hp,he⟩ := A261593CarryForest_distinct_or_split _ _ hn
    let vs := (Tree.join a b)::tail
    have hparts : (∀ t∈a::b::tail, t.valid E) := fun t hi => ht t (hp.mem_iff.mpr hi)
    have hva : ∀ t∈vs, t.valid E := by
      intro t ht'
      rcases List.mem_cons.mp ht' with rfl|hh
      · exact ⟨hparts _ (by simp),hparts _ (by simp),he⟩
      · exact hparts t (by simp [hh])
    have hshort : vs.length<n := by
      have heq := hp.length_eq
      simp only [vs,List.length_cons] at *
      omega
    obtain ⟨us,hu,hvalid,hdis⟩ := ih vs.length hshort vs hva rfl
    refine ⟨us,hu.trans ?_,hvalid,hdis⟩
    simpa [vs,Tree.labels,List.append_assoc] using (hp.flatMap_right Tree.labels).symm

private theorem A261593CarryForest_forest_value (E : ι→ℕ) (ts : List (Tree ι)) (ht : ∀ t∈ts, t.valid E) :
    ((ts.flatMap Tree.labels).map fun i => (2:ℕ)^(E i)).sum =
    ((ts.map (Tree.exponent E)).map (fun e => 2^e)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [t.sum_value E (ht _ (by simp)),ih (fun a ha => ht a (by simp [ha]))]

theorem forest_weight (E : ι→ℕ) {L : List ι} {ts : List (Tree ι)}
    (hp : (ts.flatMap Tree.labels).Perm L) (ht : ∀ t∈ts, t.valid E)
    (hn : (ts.map (Tree.exponent E)).Nodup) :
    s2 ((L.map fun i => (2:ℕ)^(E i)).sum)=ts.length := by
  have H := (hp.map (fun i => (2:ℕ)^(E i))).sum_eq
  rw [←H,A261593CarryForest_forest_value E ts ht,weight_of_distinct_powers _ hn,List.length_map]

theorem weight_iff_carry_forest (E : ι→ℕ) (L : List ι) (k : ℕ) :
    s2 ((L.map fun i => (2:ℕ)^(E i)).sum)=k ↔
      ∃ ts : List (Tree ι), (ts.flatMap Tree.labels).Perm L ∧
        (∀ t∈ts, t.valid E) ∧ (ts.map (Tree.exponent E)).Nodup ∧ ts.length=k := by
  constructor
  · intro H
    obtain ⟨ts,hp,ht,hn⟩ := A261593CarryForest_normalize E (L.map Tree.leaf) (by
      intro t hmem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmem
      trivial)
    have hl : (ts.flatMap Tree.labels).Perm L := by simpa [List.flatMap_map,Tree.labels] using hp
    exact ⟨ts,hl,ht,hn,(forest_weight E hl ht hn).symm.trans H⟩
  · rintro ⟨ts,hp,ht,hn,rfl⟩
    exact forest_weight E hp ht hn

end A261593Carry

end

section

/-! A finite set of labelled forest shapes suffices for all choices of exponents. -/

namespace A261593Carry

open OMA.S_oeis_a261593

variable {ι : Type*}

def Tree.depth : Tree ι → ℕ
  | .leaf _ => 0
  | .join a b => max a.depth b.depth+1

theorem Tree.depth_lt_labels (t : Tree ι) : t.depth<t.labels.length := by
  induction t with
  | leaf x => simp [depth,labels]
  | join a b ha hb =>
    simp only [depth,labels,List.length_append]
    omega

def treeChoices [DecidableEq ι] (S : Finset ι) : ℕ→Finset (Tree ι)
  | 0 => S.image Tree.leaf
  | n+1 => let p := treeChoices S n
           p ∪ (p.product p).image (fun ab => Tree.join ab.1 ab.2)

theorem mem_treeChoices [DecidableEq ι] (S : Finset ι) (n : ℕ) (t : Tree ι)
    (hn : t.depth≤n) (hl : ∀ i∈t.labels, i∈S) : t∈treeChoices S n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | leaf i => exact Finset.mem_image.mpr ⟨i,hl i (by simp [Tree.labels]),rfl⟩
    | join a b => simp [Tree.depth] at hn
  | succ n ih =>
    cases t with
    | leaf i =>
      exact Finset.mem_union_left _ (ih _ (by simp [Tree.depth]) hl)
    | join a b =>
      simp only [Tree.depth] at hn
      have ha := ih a (by omega) (fun i hi => hl i (by simp [Tree.labels,hi]))
      have hb := ih b (by omega) (fun i hi => hl i (by simp [Tree.labels,hi]))
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)

def listChoices {α : Type*} [DecidableEq α] (S : Finset α) : ℕ→Finset (List α)
  | 0 => {[]}
  | k+1 => (S.product (listChoices S k)).image (fun al => al.1::al.2)

theorem mem_listChoices {α : Type*} [DecidableEq α] (S : Finset α) (L : List α)
    (h : ∀ a∈L, a∈S) : L∈listChoices S L.length := by
  induction L with
  | nil => simp [listChoices]
  | cons a L ih =>
    have ha := h a (by simp)
    have hL := ih (fun x hx => h x (by simp [hx]))
    exact Finset.mem_image.mpr ⟨(a,L),Finset.mem_product.mpr ⟨ha,hL⟩,rfl⟩

def forestChoices [DecidableEq ι] (L : List ι) (k : ℕ) : Finset (List (Tree ι)) :=
  listChoices (treeChoices L.toFinset L.length) k

private theorem A261593FiniteForests_labels_length_le {ts : List (Tree ι)} {t : Tree ι} (ht : t∈ts) :
    t.labels.length≤(ts.flatMap Tree.labels).length := by
  induction ts with
  | nil => contradiction
  | cons s ts ih =>
    simp only [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp ht with E|H
    · rw [E]; omega
    · exact Nat.le_add_left_of_le (ih H)

theorem mem_forestChoices [DecidableEq ι] (L : List ι) (ts : List (Tree ι))
    (h : (ts.flatMap Tree.labels).Perm L) : ts∈forestChoices L ts.length := by
  apply mem_listChoices
  intro t ht
  apply mem_treeChoices
  · have hh := A261593FiniteForests_labels_length_le ht
    rw [h.length_eq] at hh
    exact t.depth_lt_labels.le.trans hh
  · intro i hi
    apply List.mem_toFinset.mpr
    exact h.mem_iff.mp (List.mem_flatMap.mpr ⟨t,ht,hi⟩)

def certificate (E : ι→ℕ) (L : List ι) (k : ℕ) (ts : List (Tree ι)) : Prop :=
  (ts.flatMap Tree.labels).Perm L ∧ (∀ t∈ts, t.valid E) ∧
    (ts.map (Tree.exponent E)).Nodup ∧ ts.length=k

theorem weight_iff_finite_forest [DecidableEq ι] (E : ι→ℕ) (L : List ι) (k : ℕ) :
    s2 ((L.map fun i => (2:ℕ)^(E i)).sum)=k ↔
      ∃ ts∈forestChoices L k, certificate E L k ts := by
  rw [weight_iff_carry_forest E L k]
  constructor
  · rintro ⟨ts,hl,ht,hn,hk⟩
    exact ⟨ts,hk ▸ mem_forestChoices L ts hl,hl,ht,hn,hk⟩
  · rintro ⟨ts,_,hc⟩
    exact ⟨ts,hc⟩

theorem infinite_fixed_forest {α : Type*} [DecidableEq ι] {X : Set α} (hX : X.Infinite)
    (E : α→ι→ℕ) (L : List ι) (k : ℕ)
    (H : ∀ x∈X, s2 ((L.map fun i => (2:ℕ)^(E x i)).sum)=k) :
    ∃ ts∈forestChoices L k, {x∈X | certificate (E x) L k ts}.Infinite := by
  classical
  by_contra! bad
  apply hX
  apply ((forestChoices L k).finite_toSet.biUnion (fun ts hts => bad ts hts)).subset
  intro x hx
  obtain ⟨ts,hts,hs⟩ := (weight_iff_finite_forest (E x) L k).mp (H x hx)
  exact Set.mem_iUnion₂.mpr ⟨ts,hts,hx,hs⟩

end A261593Carry

end

section

/-! An infinite family of equal-weight binary power sums contains two exponent
assignments whose entire nonnegative arithmetic ray has that same weight. -/

namespace A261593Carry

open OMA.S_oeis_a261593

variable {ι : Type*}

def Tree.first : Tree ι → ι
  | .leaf i => i
  | .join a _ => a.first

def ray (E V : ι→ℕ) (t : ℕ) : ι→ℕ := fun i => E i+t*V i

theorem Tree.exponent_ray (s : Tree ι) (E V : ι→ℕ) (t : ℕ) :
    s.exponent (ray E V t)=s.exponent E+t*V s.first := by
  induction s with
  | leaf i => rfl
  | join a b ha _ =>
    simp only [exponent,first,ha]
    omega

theorem Tree.valid_ray (s : Tree ι) (E V : ι→ℕ) (t : ℕ)
    (h0 : s.valid E) (h1 : s.valid (ray E V 1)) : s.valid (ray E V t) := by
  induction s with
  | leaf => trivial
  | join a b ha hb =>
    obtain ⟨ha0,hb0,e0⟩ := h0
    obtain ⟨ha1,hb1,e1⟩ := h1
    refine ⟨ha ha0 ha1,hb hb0 hb1,?_⟩
    rw [Tree.exponent_ray,Tree.exponent_ray,e0] at e1 ⊢
    have he : V a.first=V b.first := by omega
    rw [he]

theorem certificate_ray {ts : List (Tree ι)} {E V : ι→ℕ} {L : List ι} {k : ℕ}
    (h0 : certificate E L k ts) (h1 : certificate (ray E V 1) L k ts)
    (gap : ∀ a∈ts, ∀ b∈ts, b.exponent E-a.exponent E ≤
      b.exponent (ray E V 1)-a.exponent (ray E V 1)) (t : ℕ) :
    certificate (ray E V t) L k ts := by
  obtain ⟨hp,hv,hn,hk⟩ := h0
  refine ⟨hp,fun a ha => a.valid_ray E V t (hv a ha) (h1.2.1 a ha),?_,hk⟩
  have strict (a b : Tree ι) (ha : a∈ts) (hb : b∈ts) (h : a.exponent E<b.exponent E) :
      a.exponent (ray E V t)<b.exponent (ray E V t) := by
    have G := gap a ha b hb
    simp only [Tree.exponent_ray,one_mul] at G
    have H : V a.first≤V b.first := by omega
    rw [Tree.exponent_ray,Tree.exponent_ray]
    exact Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_left t H)
  apply (List.Nodup.of_map _ hn).map_on
  intro a ha b hb he
  apply List.inj_on_of_nodup_map hn ha hb
  rcases lt_trichotomy (a.exponent E) (b.exponent E) with H|H|H
  · exact ((strict a b ha hb H).ne he).elim
  · exact H
  · exact ((strict b a hb ha H).ne he.symm).elim

theorem infinite_power_sum_ray {α ν : Type*} [Finite ι] [DecidableEq ι] [Finite ν]
    {X : Set α} (hX : X.Infinite) (extra : α→ν→ℕ)
    (E : α→ι→ℕ) (L : List ι) (k : ℕ)
    (H : ∀ x∈X, s2 ((L.map fun i => (2:ℕ)^(E x i)).sum)=k) :
    ∃ x∈X, ∃ y∈X, x≠y ∧ extra x≤extra y ∧ E x≤E y ∧
      ∀ t : ℕ, s2 ((L.map fun i => (2:ℕ)^(E x i+t*(E y i-E x i))).sum)=k := by
  classical
  obtain ⟨ts,_,hInf⟩ := infinite_fixed_forest hX E L k H
  let f := hInf.natEmbedding {x∈X | certificate (E x) L k ts}
  let p : ℕ→α := fun n => (f n).val
  let gaps (z : α) (ij : Fin ts.length × Fin ts.length) :=
    (ts.get ij.2).exponent (E z)-(ts.get ij.1).exponent (E z)
  let obs (n : ℕ) := (extra (p n),E (p n),gaps (p n))
  obtain ⟨r,s,hrs,hobs⟩ := wellQuasiOrdered_le obs
  let x := p r
  let y := p s
  have hx : x∈X ∧ certificate (E x) L k ts := (f r).property
  have hy : y∈X ∧ certificate (E y) L k ts := (f s).property
  have hs : extra x≤extra y ∧ E x≤E y ∧ gaps x≤gaps y := hobs
  refine ⟨x,hx.1,y,hy.1,fun h => hrs.ne (f.injective (Subtype.ext h)),hs.1,hs.2.1,?_⟩
  intro t
  let V : ι→ℕ := fun i => E y i-E x i
  have eq : ray (E x) V 1=E y := by
    funext i
    simpa only [ray,V,one_mul] using (Nat.add_sub_of_le (hs.2.1 i))
  have G : ∀ a∈ts, ∀ b∈ts, b.exponent (E x)-a.exponent (E x) ≤
      b.exponent (ray (E x) V 1)-a.exponent (ray (E x) V 1) := by
    rw [eq]
    intro a ha b hb
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
    exact hs.2.2 (i,j)
  have R := certificate_ray hx.2 (by rw [eq]; exact hy.2) G t
  exact (weight_iff_carry_forest (ray (E x) V t) L k).mpr ⟨ts,R⟩

end A261593Carry

end

section

/-! An infinite fixed-weight family of odd squares admits an input-bit ray. -/

namespace A261593Carry

open OMA.S_oeis_a261593

def sparseNumber {m : ℕ} (x : Fin m→ℕ) : ℕ :=
  (((List.finRange m).map x).map fun i => 2^i).sum

def squareLabels (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap (fun i => (List.finRange m).map (fun j => (i,j)))

private theorem A261593SquareRay_cross_sum {ι : Type*} (L M : List ι) (x : ι→ℕ) :
    ((L.flatMap (fun a => M.map (fun b => (a,b)))).map
      (fun p => (2:ℕ)^(x p.1+x p.2))).sum=
    (L.map (fun i => 2^(x i))).sum*(M.map (fun i => 2^(x i))).sum := by
  have row (a : ι) : (M.map (fun b => 2^(x a+x b))).sum=2^(x a)*(M.map (fun b => 2^(x b))).sum := by
    induction M with
    | nil => simp
    | cons b M ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih,pow_add,mul_add]
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,add_mul,ih]
    simpa only [List.map_map,Function.comp_def] using
      congrArg (fun z => z+(L.map (fun i => 2^(x i))).sum*(M.map (fun i => 2^(x i))).sum) (row a)

theorem square_expansion {m : ℕ} (x : Fin m→ℕ) :
    ((squareLabels m).map (fun p => (2:ℕ)^(x p.1+x p.2))).sum=(sparseNumber x)^2 := by
  simpa [squareLabels,sparseNumber,pow_two,List.map_map,Function.comp_def] using
    A261593SquareRay_cross_sum (List.finRange m) (List.finRange m) x

theorem sparse_weight {m : ℕ} {x : Fin m→ℕ} (hx : StrictMono x) : s2 (sparseNumber x)=m := by
  rw [sparseNumber,weight_of_distinct_powers _ ((List.nodup_finRange m).map hx.injective)]
  simp

theorem sparse_odd {k : ℕ} {x : Fin (k+1)→ℕ} (hx : StrictMono x) (hz : x 0=0) : Odd (sparseNumber x) := by
  let L := (List.finRange (k+1)).map x
  have nd : L.Nodup := (List.nodup_finRange _).map hx.injective
  have E : ∑ i ∈ L.toFinset, 2^i=sparseNumber x := List.sum_toFinset _ nd
  have Q := Finset.toFinset_bitIndices_sum_two_pow L.toFinset
  rw [E] at Q
  apply Nat.odd_iff.mpr
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  apply Nat.mem_bitIndices.mp
  apply List.mem_toFinset.mp
  rw [Q]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨0,List.mem_finRange _,hz⟩)

private theorem A261593SquareRay_realize_indices {m : ℕ} (n : ℕ) (hn : Odd n) (hm : n.bitIndices.length=m) :
    ∃ x : Fin m→ℕ, StrictMono x ∧ (∃ i, x i=0) ∧ sparseNumber x=n := by
  subst m
  refine ⟨n.bitIndices.get,?_,?_,?_⟩
  · intro i j hij
    exact List.pairwise_iff_get.mp Nat.bitIndices_sorted.pairwise i j hij
  · apply List.mem_iff_get.mp
    exact Nat.mem_bitIndices.mpr (Nat.mod_two_eq_one_iff_testBit_zero.mp (Nat.odd_iff.mp hn))
  · rw [sparseNumber,List.map_get_finRange,Nat.sum_map_two_pow_bitIndices]

theorem original_infinite_square_ray {k : ℕ}
    (H : {n : ℕ | Odd n ∧ s2 n=k+1 ∧ s2 (n^2)=k+1}.Infinite) :
    ∃ x v : Fin (k+1)→ℕ, StrictMono x ∧ x 0=0 ∧ Monotone v ∧ v 0=0 ∧ v≠0 ∧
      ∀ t : ℕ, let n := sparseNumber (ray x v t)
        Odd n ∧ s2 n=k+1 ∧ s2 (n^2)=k+1 := by
  let X : Set (Fin (k+1)→ℕ) := {x | StrictMono x ∧ x 0=0 ∧ s2 ((sparseNumber x)^2)=k+1}
  have XI : X.Infinite := by
    intro XF
    apply H
    apply (XF.image sparseNumber).subset
    rintro n ⟨ho,hw,hs⟩
    obtain ⟨x,hx,⟨i,hi⟩,he⟩ := A261593SquareRay_realize_indices n ho ((weight_bit_indices n).symm.trans hw)
    have hz : x 0=0 := by have hle := hx.monotone (Fin.zero_le i); omega
    exact ⟨x,⟨hx,hz,he ▸ hs⟩,he⟩
  let extra (x : Fin (k+1)→ℕ) : (Fin (k+1) ⊕ (Fin (k+1) × Fin (k+1)))→ℕ :=
    Sum.elim x (fun ij => x ij.2-x ij.1)
  let E (x : Fin (k+1)→ℕ) (p : Fin (k+1) × Fin (k+1)) := x p.1+x p.2
  have HH (x) (hx : x∈X) :
      s2 (((squareLabels (k+1)).map (fun p => (2:ℕ)^(E x p))).sum)=k+1 := by
    rw [show ((squareLabels (k+1)).map (fun p => (2:ℕ)^(E x p))).sum=(sparseNumber x)^2 from square_expansion x]
    exact hx.2.2
  obtain ⟨x,hx,y,hy,hne,hex,_,hr⟩ := infinite_power_sum_ray XI extra E (squareLabels (k+1)) (k+1) HH
  let v : Fin (k+1)→ℕ := fun i => y i-x i
  have hxy (i) : x i≤y i := hex (.inl i)
  have hmono : Monotone v := by
    intro i j hij
    have G : x j-x i≤y j-y i := hex (.inr (i,j))
    have A := hx.1.monotone hij
    have B := hy.1.monotone hij
    have R := hxy i
    have S := hxy j
    dsimp [v]
    omega
  have vz : v 0=0 := by dsimp [v]; rw [hx.2.1,hy.2.1]
  have vne : v≠0 := by
    intro he
    apply hne
    funext i
    have Q := congrFun he i
    change y i-x i=0 at Q
    have R := hxy i
    omega
  refine ⟨x,v,hx.1,hx.2.1,hmono,vz,vne,?_⟩
  intro t
  have hm : StrictMono (ray x v t) := by
    intro i j hij
    exact Nat.add_lt_add_of_lt_of_le (hx.1 hij) (Nat.mul_le_mul_left t (hmono hij.le))
  have hz : ray x v t 0=0 := by simp [ray,hx.2.1,vz]
  refine ⟨sparse_odd hm hz,sparse_weight hm,?_⟩
  rw [←square_expansion]
  have P : (fun p => (2:ℕ)^((ray x v t) p.1+(ray x v t) p.2))=
      (fun p : Fin (k+1) × Fin (k+1) => 2^(E x p+t*(E y p-E x p))) := by
    funext ⟨i,j⟩
    congr 1
    have hi := hxy i
    have hj := hxy j
    have Δ : y i+y j-(x i+x j)=(y i-x i)+(y j-x j) := by omega
    dsimp only [ray,v,E]
    rw [Δ,mul_add]
    omega
  rw [P]
  exact hr t

end A261593Carry

end

section

/-! Binary coefficient-weight separation for arbitrary natural polynomials. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial

def coefficientWeight (P : ℕ[X]) : ℕ := P.sum fun _ a => s2 a

private theorem A261593PolynomialWeight_packed_blocks (f : ℕ→ℕ) (t n : ℕ) (hf : ∀ i<n, f i<2^t) :
    (∑ i ∈ Finset.range n, f i*2^(t*i))<2^(t*n) ∧
    s2 (∑ i ∈ Finset.range n, f i*2^(t*i))=∑ i ∈ Finset.range n, s2 (f i) := by
  induction n with
  | zero => simp [show s2 0=0 by decide]
  | succ n ih =>
    obtain ⟨hbound,hweight⟩ := ih (fun i hi => hf i (by omega))
    have fn : f n<2^t := hf n (by omega)
    let S := ∑ i ∈ Finset.range n, f i*2^(t*i)
    let M := (2:ℕ)^(t*n)
    have small : S<M := hbound
    have term : S+f n*M<(f n+1)*M := by rw [add_mul,one_mul]; omega
    have big := Nat.mul_le_mul_right M (show f n+1≤2^t by omega)
    rw [Finset.sum_range_succ,Finset.sum_range_succ (f:=fun i => s2 (f i))]
    constructor
    · change S+f n*M<2^(t*(n+1))
      rw [show t*(n+1)=t+t*n by ring,pow_add]
      exact term.trans_le big
    · rw [mul_comm (f n) _,separated_weight hbound,hweight]

theorem weight_eval (P : ℕ[X]) (t : ℕ) (ht : P.eval 1≤t) :
    s2 (P.eval (2^t))=coefficientWeight P := by
  have H : P.eval 1=∑ i ∈ Finset.range (P.natDegree+1),P.coeff i := by
    simp [Polynomial.eval_eq_sum_range]
  have hh : ∀ i<P.natDegree+1,P.coeff i<2^t := by
    intro i hi
    have L := Finset.single_le_sum (f:=P.coeff) (fun j _ => Nat.zero_le (P.coeff j))
      (Finset.mem_range.mpr hi)
    have pt := Nat.lt_two_pow_self (n:=t)
    omega
  have Q := (A261593PolynomialWeight_packed_blocks P.coeff t (P.natDegree+1) hh).2
  rw [Polynomial.eval_eq_sum_range,coefficientWeight,P.sum_over_range (fun _ => (by decide : s2 0=0))]
  simpa only [pow_mul] using Q

theorem weight_pair_of_ray (P : ℕ[X]) (k : ℕ)
    (H : ∀ t : ℕ, s2 (P.eval (2^t))=k ∧ s2 ((P.eval (2^t))^2)=k) :
    coefficientWeight P=k ∧ coefficientWeight (P^2)=k := by
  let t := P.eval 1+(P^2).eval 1
  obtain ⟨ha,hb⟩ := H t
  have hu := weight_eval P t (by dsimp [t]; omega)
  have hv := weight_eval (P^2) t (by dsimp [t]; omega)
  rw [Polynomial.eval_pow] at hv
  exact ⟨hu.symm.trans ha,hv.symm.trans hb⟩

end A261593Polynomial

end

section

/-! The original infinitude question is equivalent to a nonconstant polynomial
with odd constant and prescribed coefficient weights before and after squaring. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Carry Polynomial

private noncomputable def A261593PolynomialCriterion_slopePolynomial {ι : Type*} (L : List ι) (x v : ι→ℕ) : ℕ[X] :=
  (L.map fun i => Polynomial.monomial (v i) (2^(x i))).sum

private theorem A261593PolynomialCriterion_eval_slopePolynomial {ι : Type*} (L : List ι) (x v : ι→ℕ) (t : ℕ) :
    (A261593PolynomialCriterion_slopePolynomial L x v).eval (2^t)=(L.map (fun i => 2^(x i+t*v i))).sum := by
  induction L with
  | nil => simp [A261593PolynomialCriterion_slopePolynomial]
  | cons a L ih =>
    change (Polynomial.monomial (v a) (2^(x a))+A261593PolynomialCriterion_slopePolynomial L x v).eval (2^t)=_
    rw [Polynomial.eval_add,Polynomial.eval_monomial,ih,List.map_cons,List.sum_cons,pow_add,pow_mul]

private theorem A261593PolynomialCriterion_slope_coeff_pos {ι : Type*} (L : List ι) (x v : ι→ℕ) (i : ι) (hi : i∈L) :
    0<(A261593PolynomialCriterion_slopePolynomial L x v).coeff (v i) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    change 0<(Polynomial.monomial (v a) (2^(x a))+A261593PolynomialCriterion_slopePolynomial L x v).coeff (v i)
    rw [Polynomial.coeff_add]
    rcases List.mem_cons.mp hi with rfl|h
    · rw [Polynomial.coeff_monomial]
      simp
    · have H := ih h
      omega

private theorem A261593PolynomialCriterion_odd_eval_double (P : ℕ[X]) (B : ℕ) : Odd (P.eval (2*B)) ↔ Odd (P.coeff 0) := by
  have E := congrArg (fun Q : ℕ[X] => Q.eval (2*B)) (Polynomial.X_mul_divX_add P)
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at E
  rw [←E,show 2*B*(P.divX.eval (2*B))=2*(B*(P.divX.eval (2*B))) by ring,
    Nat.odd_iff,Nat.odd_iff]
  omega

private theorem A261593PolynomialCriterion_eval_ge_base {P : ℕ[X]} (hP : 0<P.natDegree) {B : ℕ} (hB : 0<B) : B≤P.eval B := by
  have p0 : P≠0 := by rintro rfl; simp at hP
  have lc : 0<P.coeff P.natDegree := Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr p0)
  have hp := Nat.pow_le_pow_right hB (show 1≤P.natDegree by omega)
  rw [pow_one] at hp
  have hm := Nat.mul_le_mul_right (B^P.natDegree) (show 1≤P.coeff P.natDegree by omega)
  rw [one_mul] at hm
  have hs := Finset.single_le_sum (f:=fun i => P.coeff i*B^i) (fun j _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self P.natDegree))
  rw [Polynomial.eval_eq_sum_range]
  exact hp.trans (hm.trans hs)

theorem original_infinite_iff_polynomial {k : ℕ} :
    {n : ℕ | Odd n ∧ s2 n=k+1 ∧ s2 (n^2)=k+1}.Infinite ↔
      ∃ P : ℕ[X], 0<P.natDegree ∧ Odd (P.coeff 0) ∧
        coefficientWeight P=k+1 ∧ coefficientWeight (P^2)=k+1 := by
  constructor
  · intro H
    obtain ⟨x,v,_,_,_,_,hv,hall⟩ := original_infinite_square_ray H
    let P := A261593PolynomialCriterion_slopePolynomial (List.finRange (k+1)) x v
    have E (t : ℕ) : P.eval (2^t)=sparseNumber (ray x v t) := by
      simpa [P,sparseNumber,ray,List.map_map,Function.comp_def] using
        A261593PolynomialCriterion_eval_slopePolynomial (List.finRange (k+1)) x v t
    have pos : ∃ i, 0<v i := by
      by_contra! hn
      exact hv (funext fun i => (Nat.eq_zero_of_le_zero (hn i)))
    obtain ⟨i,hi⟩ := pos
    have hc := A261593PolynomialCriterion_slope_coeff_pos (List.finRange (k+1)) x v i (List.mem_finRange i)
    have hd : 0<P.natDegree := hi.trans_le (Polynomial.le_natDegree_of_ne_zero (Nat.ne_of_gt hc))
    have ho : Odd (P.eval (2^1)) := (E 1) ▸ (hall 1).1
    refine ⟨P,hd,(A261593PolynomialCriterion_odd_eval_double P 1).mp ho,weight_pair_of_ray P (k+1) ?_⟩
    intro t
    rw [E]
    exact (hall t).2
  · rintro ⟨P,hp,ho,hk,hs⟩
    apply Set.infinite_of_forall_exists_gt
    intro N
    let u := N+P.eval 1+(P^2).eval 1
    let t := u+1
    have H := Nat.lt_two_pow_self (n:=t)
    have ht : N<2^t := by dsimp only [t,u] at *; omega
    have K := weight_eval P t (by dsimp only [u,t]; omega)
    have J := weight_eval (P^2) t (by dsimp only [u,t]; omega)
    rw [Polynomial.eval_pow] at J
    refine ⟨P.eval (2^t),⟨?_,K.trans hk,J.trans hs⟩,ht.trans_le (A261593PolynomialCriterion_eval_ge_base hp (by positivity))⟩
    rw [show t=u+1 from rfl,pow_succ']
    exact (A261593PolynomialCriterion_odd_eval_double P (2^u)).mpr ho

end A261593Polynomial

end

section

/-! Elementary binary-weight lemmas from the A261593 finiteness argument. -/

namespace A261593Weight

open OMA.S_oeis_a261593

private theorem A261593WeightTwoSquare_weight_rec {n : ℕ} (hn : 0<n) : s2 n=n%2+s2 (n/2) := by
  unfold s2
  rw [Nat.digits_def' (by decide : 1<2) hn,List.sum_cons]

theorem weight_zero_iff (n : ℕ) : s2 n=0 ↔ n=0 := by
  constructor
  · intro h
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_contra hn
      have H := A261593WeightTwoSquare_weight_rec (Nat.pos_of_ne_zero hn)
      have hdiv : n/2<n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hz := ih (n/2) hdiv (by omega)
      omega
  · rintro rfl
    decide

private theorem A261593WeightTwoSquare_weight_pow_two (e : ℕ) : s2 (2^e)=1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    have hp : 0<(2:ℕ)^e := by positivity
    rw [pow_succ']
    unfold s2 at ih ⊢
    rw [Nat.digits_base_mul (by decide : 1<2) hp,List.sum_cons,zero_add,ih]

theorem weight_one_iff (n : ℕ) : s2 n=1 ↔ ∃ e : ℕ, n=2^e := by
  constructor
  · intro h
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hn : 0<n := by
        by_contra! H
        obtain rfl : n=0 := by omega
        contradiction
      have Hr := A261593WeightTwoSquare_weight_rec hn
      by_cases he : n%2=0
      · obtain ⟨e,hh⟩ := ih (n/2) (Nat.div_lt_self hn (by decide)) (by omega)
        refine ⟨e+1,?_⟩
        rw [pow_succ]
        omega
      · have hh := (weight_zero_iff (n/2)).mp (by omega)
        exact ⟨0,by omega⟩
  · rintro ⟨e,rfl⟩
    exact A261593WeightTwoSquare_weight_pow_two e

theorem weight_mul_one_iff (a b : ℕ) : s2 (a*b)=1 ↔ s2 a=1 ∧ s2 b=1 := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := (weight_one_iff (a*b)).mp h
    have hl : a∣2^e := he ▸ dvd_mul_right a b
    have hr : b∣2^e := he ▸ dvd_mul_left b a
    obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hl
    obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hr
    exact ⟨(weight_one_iff a).mpr ⟨u,hu⟩,(weight_one_iff b).mpr ⟨v,hv⟩⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨u,rfl⟩ := (weight_one_iff a).mp ha
    obtain ⟨v,rfl⟩ := (weight_one_iff b).mp hb
    exact (weight_one_iff _).mpr ⟨u+v,(pow_add _ _ _).symm⟩

private theorem A261593WeightTwoSquare_four_dvd_pow_of_four_le {e : ℕ} (h : 4≤2^e) : 4∣2^e := by
  cases e with
  | zero => contradiction
  | succ e =>
    cases e with
    | zero => contradiction
    | succ e =>
      refine ⟨2^e,?_⟩
      rw [pow_succ,pow_succ]
      ring

theorem odd_square_weight_two_iff {n : ℕ} (ho : Odd n) : s2 (n^2)=2 ↔ n=3 := by
  constructor
  · intro h
    have hodd : Odd (n^2) := ho.pow
    have hmod := Nat.odd_iff.mp hodd
    have hp : 0<n^2 := by omega
    have H := A261593WeightTwoSquare_weight_rec hp
    obtain ⟨e,he⟩ := (weight_one_iff (n^2/2)).mp (by omega)
    have heq : n^2=2^(e+1)+1 := by rw [pow_succ (2:ℕ) e]; omega
    obtain ⟨m,rfl⟩ := ho
    have hprod : (2*m)*(2*m+2)=2^(e+1) := by nlinarith only [heq]
    have hl : 2*m∣2^(e+1) := hprod ▸ dvd_mul_right (2*m) (2*m+2)
    have hr : 2*m+2∣2^(e+1) := hprod ▸ dvd_mul_left (2*m+2) (2*m)
    obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hl
    obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hr
    have hm : m≠0 := by
      rintro rfl
      have HH : (2:ℕ)^(e+1)>0 := by positivity
      omega
    by_contra hne
    have h4u := A261593WeightTwoSquare_four_dvd_pow_of_four_le (show 4≤2^u by omega)
    have h4v := A261593WeightTwoSquare_four_dvd_pow_of_four_le (show 4≤2^v by omega)
    rw [←hu] at h4u
    rw [←hv] at h4v
    omega
  · rintro rfl
    decide

end A261593Weight

end

section

/-! Bounds from the unique outer products in binary-square support patterns. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem weight_shift (y e : ℕ) : s2 (2^e*y)=s2 y := by
  have h := separated_weight (x:=0) (t:=e) (y:=y) (by positivity)
  simpa [show s2 0=0 by decide] using h

theorem weight_mul_of_one {x : ℕ} (hx : s2 x=1) (y : ℕ) : s2 (x*y)=s2 y := by
  obtain ⟨e,rfl⟩ := (weight_one_iff x).mp hx
  exact weight_shift y e

private theorem A261593OuterWeights_product_weights {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    1 ≤ s2 (x*y) ∧ (s2 (x*y)=1 ↔ s2 x=1 ∧ s2 y=1) ∧
    (s2 x=1 → s2 (x*y)=s2 y) ∧ (s2 y=1 → s2 (x*y)=s2 x) := by
  refine ⟨?_,weight_mul_one_iff x y,fun h => weight_mul_of_one h y,?_⟩
  · have h := (weight_zero_iff (x*y)).1
    have p : 0<x*y := Nat.mul_pos hx hy
    omega
  · intro h
    simpa [mul_comm] using weight_mul_of_one h x

/-- If the six pair sums of three support slopes are distinct, the six square
coefficient weights cannot equal the input sum when it is at most ten. -/
theorem three_distinct_pair_sums_impossible {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (small : s2 a+s2 b+s2 c≤10)
    (heq : s2 (a^2)+s2 (a*b)+s2 (a*c)+s2 (b^2)+s2 (b*c)+s2 (c^2)=s2 a+s2 b+s2 c) :
    False := by
  rw [pow_two,pow_two,pow_two] at heq
  obtain ⟨laa,aa,_,_⟩ := A261593OuterWeights_product_weights ha ha
  obtain ⟨lab,ab,abl,abr⟩ := A261593OuterWeights_product_weights ha hb
  obtain ⟨lac,ac,acl,acr⟩ := A261593OuterWeights_product_weights ha hc
  obtain ⟨lbb,bb,_,_⟩ := A261593OuterWeights_product_weights hb hb
  obtain ⟨lbc,bc,bcl,bcr⟩ := A261593OuterWeights_product_weights hb hc
  obtain ⟨lcc,cc,_,_⟩ := A261593OuterWeights_product_weights hc hc
  by_cases A : s2 a=1 <;> by_cases B : s2 b=1 <;> by_cases C : s2 c=1 <;>
    simp_all only [and_self, false_and, and_false, true_and, and_true, iff_false, iff_true,
      not_false_eq_true, true_implies, false_implies] <;> omega

/-- With four input blocks, t counts the positive output coefficients other
than the four outer products. Their total weight is at least t+6. -/
theorem four_blocks_surplus {a b c d t : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (ht : 0<t)
    (hbudget : s2 (a^2)+s2 (a*b)+s2 (c*d)+s2 (d^2)+t ≤ s2 a+s2 b+s2 c+s2 d) :
    t+6 ≤ s2 a+s2 b+s2 c+s2 d := by
  rw [pow_two,pow_two] at hbudget
  obtain ⟨laa,aa,_,_⟩ := A261593OuterWeights_product_weights ha ha
  obtain ⟨lab,ab,abl,_⟩ := A261593OuterWeights_product_weights ha hb
  obtain ⟨lcd,cd,_,cdr⟩ := A261593OuterWeights_product_weights hc hd
  obtain ⟨ldd,dd,_,_⟩ := A261593OuterWeights_product_weights hd hd
  by_cases A : s2 a=1 <;> by_cases D : s2 d=1 <;>
    simp_all only [and_self, false_and, and_false, true_and, and_true, iff_false, iff_true,
      not_false_eq_true, true_implies, false_implies] <;> omega

end A261593Weight

end

section

/-! Recognition of a power of two among sums of two positive binary blocks. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem odd_weight_one_iff {x : ℕ} (hx : Odd x) : s2 x=1 ↔ x=1 := by
  constructor
  · intro h
    obtain ⟨e,rfl⟩ := (weight_one_iff x).mp h
    cases e with
    | zero => rfl
    | succ e =>
      rw [pow_succ] at hx
      have H := Nat.odd_iff.mp hx
      omega
  · rintro rfl
    decide

private theorem A261593PowerSums_unequal_shifts {u v a b : ℕ} (huv : u<v) (ha : Odd a) (hb : Odd b) :
    s2 (2^u*a+2^v*b)≠1 := by
  obtain ⟨t,ht⟩ : ∃ t, v=u+(t+1) := ⟨v-u-1,by omega⟩
  rw [ht,pow_add,show 2^u*a+(2^u*2^(t+1))*b=2^u*(a+2^(t+1)*b) by ring,weight_shift]
  have ho : Odd (a+2^(t+1)*b) := by
    obtain ⟨j,hj⟩ := ha
    refine ⟨j+2^t*b,?_⟩
    rw [hj,pow_succ]
    ring
  have hap := Nat.odd_iff.mp ha
  have hbp := Nat.odd_iff.mp hb
  have powpos : 0<(2:ℕ)^(t+1) := by positivity
  have pos := Nat.mul_pos powpos (show 0<b by omega)
  intro h
  have H := (odd_weight_one_iff ho).mp h
  omega

theorem simple_sum_odd_parts {u v a b : ℕ} (ha : Odd a) (hb : Odd b) :
    s2 (2^u*a+2^v*b)=1 ↔ u=v ∧ s2 (a+b)=1 := by
  by_cases h : u=v
  · subst v
    rw [←mul_add,weight_shift]
    simp
  · have hn : s2 (2^u*a+2^v*b)≠1 := by
      rcases lt_or_gt_of_ne h with hl|hg
      · exact A261593PowerSums_unequal_shifts hl ha hb
      · rw [add_comm]
        exact A261593PowerSums_unequal_shifts hg hb ha
    simp [h,hn]

theorem square_and_cross_simple {a b c u v w : ℕ} (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    s2 ((2^v*b)^2+2*(2^u*a)*(2^w*c))=1 ↔
      2*v=u+w+1 ∧ s2 (b^2+a*c)=1 := by
  have E : (2^v*b)^2+2*(2^u*a)*(2^w*c)=2^(2*v)*b^2+2^(u+w+1)*(a*c) := by
    rw [two_mul v,pow_add (2:ℕ) v v,pow_succ (2:ℕ) (u+w),pow_add (2:ℕ) u w]
    ring
  rw [E]
  exact simple_sum_odd_parts hb.pow (ha.mul hc)

private theorem A261593PowerSums_odd_square_residue {b : ℕ} (hb : Odd b) : ∃ j : ℕ, b^2=8*j+1 := by
  obtain ⟨i,hi⟩ := hb
  by_cases h : i%2=0
  · have E : i=2*(i/2) := by omega
    refine ⟨(i/2)*(2*(i/2)+1),?_⟩
    nlinarith only [congrArg (fun x : ℕ => x^2) hi,congrArg (fun x : ℕ => (2*x+1)^2) E]
  · have E : i=2*(i/2)+1 := by omega
    refine ⟨(i/2+1)*(2*(i/2)+1),?_⟩
    nlinarith only [congrArg (fun x : ℕ => x^2) hi,congrArg (fun x : ℕ => (2*x+1)^2) E]

private theorem A261593PowerSums_pow_eight_or_small (e : ℕ) : 8∣2^e ∨ 2^e=1 ∨ 2^e=2 ∨ 2^e=4 := by
  by_cases h : 3≤e
  · left
    obtain ⟨t,ht⟩ : ∃ t,e=3+t := ⟨e-3,by omega⟩
    exact ⟨2^t,by rw [ht,pow_add]; norm_num⟩
  · interval_cases e <;> decide

theorem odd_square_plus_three {b : ℕ} (hb : Odd b) : s2 (b^2+3)=1 ↔ b=1 := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := A261593PowerSums_odd_square_residue hb
    obtain ⟨e,he⟩ := (weight_one_iff _).mp h
    have E := A261593PowerSums_pow_eight_or_small e
    have HH : b^2=1 := by omega
    nlinarith
  · rintro rfl
    decide

theorem odd_square_plus_nine {b : ℕ} (hb : Odd b) : s2 (b^2+9)≠1 := by
  intro h
  obtain ⟨j,hj⟩ := A261593PowerSums_odd_square_residue hb
  obtain ⟨e,he⟩ := (weight_one_iff _).mp h
  have E := A261593PowerSums_pow_eight_or_small e
  omega

end A261593Weight

end

section

/-! Binary weights of odd factors B for which (2^h+1)B has two set bits. -/

namespace A261593Weight

open OMA.S_oeis_a261593

private theorem A261593AlternatingQuotient_two_sq_identity (h : ℕ) :
    ((2:ℕ)^h+1)*(2^h-1)+1=2^(2*h) := by
  have hp : 0<(2:ℕ)^h := by positivity
  have H : (2^h-1)+1=(2:ℕ)^h := by omega
  rw [two_mul,pow_add]
  nlinarith only [congrArg (fun x : ℕ => 2^h*x) H,H]

private theorem A261593AlternatingQuotient_reduce_binomial_dvd (h s : ℕ) :
    2^h+1 ∣ 1+2^(s+2*h) ↔ 2^h+1 ∣ 1+2^s := by
  have E : 1+2^(s+2*h)=(1+2^s)+(2^h+1)*(2^s*(2^h-1)) := by
    rw [pow_add,←A261593AlternatingQuotient_two_sq_identity h]
    ring
  rw [E]
  exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).symm

theorem binomial_dvd_exponent {h r : ℕ} (hh : 0<h) (D : 2^h+1 ∣ 1+2^r) :
    ∃ j : ℕ, r=(2*j+1)*h := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : 2*h≤r
    · let s := r-2*h
      have he : r=s+2*h := by dsimp [s]; omega
      obtain ⟨j,hj⟩ := ih s (by dsimp [s]; omega) ((A261593AlternatingQuotient_reduce_binomial_dvd h s).mp (he ▸ D))
      refine ⟨j+1,?_⟩
      rw [he,hj]
      ring
    have hlo : h≤r := by
      by_contra! bad
      have P := Nat.pow_lt_pow_right (by decide : 1<2) bad
      have Q := Nat.le_of_dvd (by positivity : 0<1+2^r) D
      omega
    let t := r-h
    have hrt : r=h+t := by dsimp [t]; omega
    have ht : t<h := by dsimp [t]; omega
    have hs : 2^h+1 ∣ 2^r+2^t := by
      refine ⟨2^t,?_⟩
      rw [hrt,pow_add]
      ring
    have hd := Nat.dvd_sub hs D
    have hp : 0<(2:ℕ)^t := by positivity
    rw [show 2^r+2^t-(1+2^r)=2^t-1 by omega] at hd
    have htz : t=0 := by
      by_contra hn
      have H := Nat.one_lt_pow hn (by decide : 1<2)
      have Q := Nat.le_of_dvd (by omega : 0<2^t-1) hd
      have P := Nat.pow_lt_pow_right (by decide : 1<2) ht
      omega
    exact ⟨0,by omega⟩

def alternatingQuotient (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => alternatingQuotient h j+2^((2*j+1)*h)*(2^h-1)

theorem alternating_quotient_mul (h j : ℕ) :
    (2^h+1)*alternatingQuotient h j=1+2^((2*j+1)*h) := by
  induction j with
  | zero => simp [alternatingQuotient,add_comm]
  | succ j ih =>
    rw [alternatingQuotient,mul_add,ih,show (2*(j+1)+1)*h=(2*j+1)*h+2*h by ring,
      pow_add,←A261593AlternatingQuotient_two_sq_identity h]
    ring

theorem mersenne_weight (h : ℕ) : s2 (2^h-1)=h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hp : 0<(2:ℕ)^h := by positivity
    have hh : 2^h-1<2^h := by omega
    have Q := separated_weight (y:=1) hh
    have he : 2^(h+1)-1=(2^h-1)+2^h := by rw [pow_succ]; omega
    have h1 : s2 1=1 := by decide
    simpa [he,ih,h1] using Q

private theorem A261593AlternatingQuotient_alternating_quotient_pos (h j : ℕ) : 0<alternatingQuotient h j := by
  induction j with
  | zero => simp [alternatingQuotient]
  | succ j ih => rw [alternatingQuotient]; omega

theorem alternating_quotient_weight {h : ℕ} (hh : 0<h) (j : ℕ) :
    s2 (alternatingQuotient h j)=1+j*h := by
  induction j with
  | zero => simpa [alternatingQuotient] using (show s2 1=1 by decide)
  | succ j ih =>
    have H := alternating_quotient_mul h j
    have P := Nat.one_lt_pow (Nat.ne_of_gt hh) (by decide : 1<2)
    have Qpos := A261593AlternatingQuotient_alternating_quotient_pos h j
    have hsep : alternatingQuotient h j<2^((2*j+1)*h) := by
      nlinarith only [H,P,Qpos,
        Nat.mul_le_mul_right (alternatingQuotient h j) (show 3≤2^h+1 by omega)]
    rw [alternatingQuotient,separated_weight hsep,ih,mersenne_weight]
    ring

theorem odd_binomial_weight_two {h b : ℕ} (hh : 0<h) (hb : Odd b)
    (hw : s2 ((2^h+1)*b)=2) :
    ∃ j : ℕ, b=alternatingQuotient h j ∧ s2 b=1+j*h := by
  obtain ⟨t,ht⟩ : ∃ t, h=t+1 := ⟨h-1,by omega⟩
  have ho : Odd (2^h+1) := ⟨2^t,by rw [ht,pow_succ]; ring⟩
  let n := (2^h+1)*b
  have hn := Nat.odd_iff.mp (ho.mul hb)
  have hpos : 0<n := by dsimp [n]; omega
  have hrec : s2 n=n%2+s2 (n/2) := by
    unfold s2
    rw [Nat.digits_def' (by decide : 1<2) hpos,List.sum_cons]
  have hw' : s2 n=2 := hw
  change n%2=1 at hn
  obtain ⟨e,he⟩ := (weight_one_iff (n/2)).mp (by omega)
  have H : n=1+2^(e+1) := by rw [pow_succ (2:ℕ) e]; omega
  have D : 2^h+1 ∣ 1+2^(e+1) := ⟨b,H.symm⟩
  obtain ⟨j,hj⟩ := binomial_dvd_exponent hh D
  have Eq : b=alternatingQuotient h j := by
    have E := alternating_quotient_mul h j
    rw [←hj,←H] at E
    exact Nat.eq_of_mul_eq_mul_left (by positivity) E.symm
  exact ⟨j,Eq,Eq ▸ alternating_quotient_weight hh j⟩

end A261593Weight

end

section

/-! Arithmetic-progression support with two nonsimple end coefficients. -/

namespace A261593Weight

open OMA.S_oeis_a261593

theorem weight_pos_of_pos {n : ℕ} (hn : 0<n) : 0 < s2 n := by
  have H := (weight_zero_iff n).mp
  omega

theorem weight_product_ge_two {a b : ℕ} (ha : 1 < s2 a) (hb : 0<b) : 2 ≤ s2 (a*b) := by
  have pa : 0<a := by
    by_contra! h
    obtain rfl : a=0 := by omega
    contradiction
  have P := weight_pos_of_pos (Nat.mul_pos pa hb)
  have H := (weight_mul_one_iff a b).mp
  omega

theorem square_weight_shift (u a : ℕ) : s2 ((2^u*a)^2)=s2 (a^2) := by
  rw [mul_pow,←pow_mul,weight_shift]

theorem product_weight_shift (u v a b : ℕ) :
    s2 ((2^u*a)*(2^v*b))=s2 (a*b) := by
  rw [show (2^u*a)*(2^v*b)=2^(u+v)*(a*b) by rw [pow_add]; ring,weight_shift]

theorem three_ap_nine_heavy_ends {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hA : 1 < s2 a) (hC : 1 < s2 c)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=9) : False := by
  have u := weight_product_ge_two (b:=a) hA ha
  have v := weight_product_ge_two hA hb
  have w := weight_product_ge_two hC hb
  have z := weight_product_ge_two (b:=c) hC hc
  rw [←pow_two] at u z
  rw [mul_comm c b] at w
  have mid := weight_pos_of_pos (show 0<b^2+2*a*c by positivity)
  have ua : s2 (a^2)=2 := by omega
  have zc : s2 (c^2)=2 := by omega
  have m1 : s2 (b^2+2*a*c)=1 := by omega
  obtain ⟨i,A,hAo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt ha)
  obtain ⟨j,B,hBo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hb)
  obtain ⟨k,C,hCo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hc)
  rw [square_weight_shift] at ua zc
  have A3 := (odd_square_weight_two_iff hAo).1 ua
  have C3 := (odd_square_weight_two_iff hCo).1 zc
  have M := ((square_and_cross_simple hAo hBo hCo).mp m1).2
  rw [A3,C3] at M
  exact odd_square_plus_nine hBo M

private theorem A261593ThreeAP_shift_683_nine (x y : ℕ) : s2 (2^x*683^2+2^y*9)≠2 := by
  by_cases h : x≤y
  · let d := y-x
    have e : y=x+d := by dsimp [d]; omega
    rw [e,pow_add,show 2^x*683^2+(2^x*2^d)*9=2^x*(683^2+2^d*9) by ring,weight_shift]
    by_cases hd : 19≤d
    · have P := Nat.pow_le_pow_right (by decide : 0<2) hd
      rw [separated_weight (show 683^2<2^d by omega)]
      decide
    · interval_cases d <;> decide +kernel
  · let d := x-y
    have e : x=y+d := by dsimp [d]; omega
    rw [e,pow_add,show (2^y*2^d)*683^2+2^y*9=2^y*(9+2^d*683^2) by ring,weight_shift]
    by_cases hd : 4≤d
    · have P := Nat.pow_le_pow_right (by decide : 0<2) hd
      rw [separated_weight (show 9<2^d by omega)]
      decide
    · interval_cases d <;> decide +kernel

theorem three_ap_ten_both_square_two {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hin : s2 a+s2 b+s2 c=10) (ua : s2 (a^2)=2) (zc : s2 (c^2)=2)
    (hout : s2 (a^2)+s2 (a*b)+s2 (b^2+2*a*c)+s2 (b*c)+s2 (c^2)=10) : False := by
  obtain ⟨i,A,hAo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt ha)
  obtain ⟨j,B,hBo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hb)
  obtain ⟨k,C,hCo,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hc)
  rw [square_weight_shift] at ua zc
  obtain rfl : A=3 := (odd_square_weight_two_iff hAo).mp ua
  obtain rfl : C=3 := (odd_square_weight_two_iff hCo).mp zc
  simp only [weight_shift] at hin
  simp only [square_weight_shift,product_weight_shift,show s2 (3^2)=2 by decide,
    mul_comm B 3] at hout
  have u3 : s2 3=2 := by decide
  have bpos : 0<B := by have H := Nat.odd_iff.mp hBo; omega
  have v := weight_product_ge_two (show 1 < s2 3 by decide) bpos
  have mpos := weight_pos_of_pos (show 0<(2^j*B)^2+2*(2^i*3)*(2^k*3) by positivity)
  have vw : s2 ((2^1+1)*B)=2 := by change s2 (3*B)=2; omega
  obtain ⟨l,hle,hlw⟩ := odd_binomial_weight_two (h:=1) (by decide) hBo vw
  have hl : l=5 := by omega
  have BB : B=683 := by rw [hle,hl]; decide
  rw [BB] at hout
  have E : (2^j*683)^2+2*(2^i*3)*(2^k*3)=2^(j+j)*683^2+2^(i+k+1)*9 := by
    rw [pow_add (2:ℕ) j j,pow_succ (2:ℕ) (i+k),pow_add (2:ℕ) i k]
    ring
  rw [E] at hout
  have V : s2 (3*683)=2 := by decide +kernel
  have H := A261593ThreeAP_shift_683_nine (j+j) (i+k+1)
  omega

end A261593Weight

end

section

/-! Cardinality bounds on the support and square support of a polynomial witness. -/

namespace A261593Polynomial

open OMA.S_oeis_a261593 A261593Weight Polynomial
open scoped Pointwise

theorem add_mem_square_support {P : ℕ[X]} {i j : ℕ} (hi : i∈P.support) (hj : j∈P.support) :
    i+j∈(P^2).support := by
  apply Polynomial.mem_support_iff.mpr
  rw [pow_two,Polynomial.coeff_mul]
  have Q := Finset.single_le_sum (f:=fun ij : ℕ×ℕ => P.coeff ij.1*P.coeff ij.2)
    (fun ij _ => Nat.zero_le _) (show (i,j)∈Finset.HasAntidiagonal.antidiagonal (i+j) from Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  have A := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp hi)
  have B := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp hj)
  exact Nat.ne_of_gt ((Nat.mul_pos A B).trans_le Q)

theorem square_support (P : ℕ[X]) : (P^2).support=P.support+P.support := by
  ext n
  constructor
  · intro hn
    by_contra bad
    apply Polynomial.mem_support_iff.mp hn
    rw [pow_two,Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hij
    by_cases h : i∈P.support
    · have H : j∉P.support := fun hj => bad (Finset.mem_add.mpr ⟨i,h,j,hj,Finset.HasAntidiagonal.mem_antidiagonal.mp hij⟩)
      simp [Polynomial.notMem_support_iff.mp H]
    · simp [Polynomial.notMem_support_iff.mp h]
  · rintro h
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp h
    exact add_mem_square_support hi hj

theorem subset_weight_bound (P : ℕ[X]) (S : Finset ℕ) (hs : S⊆P.support) :
    S.card≤∑ i ∈ S, s2 (P.coeff i) := by
  calc
    S.card = ∑ _i ∈ S, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      weight_pos_of_pos (Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp (hs hi)))

theorem coefficient_budget (P : ℕ[X]) (S : Finset ℕ) (hs : S⊆P.support) :
    (∑ i ∈ S, s2 (P.coeff i))+(P.support.card-S.card)≤coefficientWeight P := by
  have H := subset_weight_bound P (P.support\S) (fun i hi => (Finset.mem_sdiff.mp hi).1)
  rw [Finset.card_sdiff_of_subset hs] at H
  have E := Finset.sum_sdiff (f:=fun i => s2 (P.coeff i)) hs
  change _ ≤ ∑ i ∈ P.support, s2 (P.coeff i)
  omega

theorem sumset_card_lower (S : Finset ℕ) (hz : 0∈S) :
    2*S.card-1≤(S+S).card := by
  let m := S.max' ⟨0,hz⟩
  let T := (S.erase 0).image (fun i => m+i)
  have hm : m∈S := Finset.max'_mem _ _
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro a ha hat
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hat
    have nz := (Finset.mem_erase.mp hi).1
    have bound : a ≤ m := Finset.le_max' _ _ ha
    omega
  have sub : S∪T⊆S+S := by
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · exact Finset.mem_add.mpr ⟨0,hz,a,h,zero_add a⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_add.mpr ⟨m,hm,i,(Finset.mem_erase.mp hi).2,rfl⟩
  have H := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at H
  have ht : T.card=S.card-1 := by
    rw [show T=(S.erase 0).image (fun i => m+i) from rfl,
      Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h),Finset.card_erase_of_mem hz]
  omega

theorem witness_support_range {P : ℕ[X]} (hp : 0<P.natDegree) (h0 : Odd (P.coeff 0))
    (hs : coefficientWeight (P^2)≤10) : 2≤P.support.card ∧ P.support.card≤5 := by
  have zpos := Nat.odd_iff.mp h0
  have hz : 0∈P.support := Polynomial.mem_support_iff.mpr (by omega)
  have P0 : P≠0 := by rintro rfl; simp at hp
  have hd : P.natDegree∈P.support := Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr P0)
  have lb := sumset_card_lower P.support hz
  rw [←square_support P] at lb
  have ub : (P^2).support.card≤coefficientWeight (P^2) := subset_weight_bound _ _ (fun _ h => h)
  exact ⟨Finset.one_lt_card.mpr ⟨0,hz,P.natDegree,hd,(Nat.ne_of_gt hp).symm⟩,by omega⟩

end A261593Polynomial

end
namespace WeightFourteen
open Polynomial A261593Polynomial OMA.S_oeis_a261593

/-- A polynomial witness of a specified support size. -/
def Witness (m : ℕ) : Prop :=
  ∃ P : ℕ[X], 0<P.natDegree ∧ Odd (P.coeff 0) ∧ P.support.card=m ∧
    coefficientWeight P=14 ∧ coefficientWeight (P^2)=14

theorem exactly_six_cases :
    {n : ℕ | Odd n ∧ s2 n=14 ∧ s2 (n^2)=14}.Infinite ↔
      ∃ m ∈ Finset.Icc 2 7, Witness m := by
  constructor
  · intro inf
    obtain ⟨P,hd,ho,hw,hq⟩ := (original_infinite_iff_polynomial (k:=13)).mp inf
    have zero_in : 0∈P.support := Polynomial.mem_support_iff.mpr (Nat.ne_of_gt (Odd.pos ho))
    have ne_zero : P≠0 := by rintro rfl; simp at hd
    have top_in : P.natDegree∈P.support :=
      Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr ne_zero)
    have low := Finset.one_lt_card.mpr ⟨0,zero_in,P.natDegree,top_in,(Nat.ne_of_gt hd).symm⟩
    have growth := sumset_card_lower P.support zero_in
    rw [←square_support P] at growth
    have budget : (P^2).support.card≤coefficientWeight (P^2) :=
      subset_weight_bound _ _ (fun _ h => h)
    refine ⟨P.support.card, Finset.mem_Icc.mpr ⟨low,by omega⟩,P,hd,ho,rfl,hw,hq⟩
  · rintro ⟨m,_,P,hd,ho,_,hw,hq⟩
    exact (original_infinite_iff_polynomial (k:=13)).mpr ⟨P,hd,ho,hw,hq⟩

theorem finite_of_exclusions (two : ¬Witness 2) (three : ¬Witness 3)
    (four : ¬Witness 4) (five : ¬Witness 5) (six : ¬Witness 6) (seven : ¬Witness 7) :
    {n : ℕ | Odd n ∧ s2 n=14 ∧ s2 (n^2)=14}.Finite := by
  by_contra infinite
  obtain ⟨m,hm,w⟩ := exactly_six_cases.mp infinite
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
  interval_cases m <;> contradiction

end WeightFourteen
#print axioms WeightFourteen.exactly_six_cases
#print axioms WeightFourteen.finite_of_exclusions

namespace A261593Weight
open OMA.S_oeis_a261593

theorem fifteen_family (h : ℕ) (hh : 59 ≤ h) :
    let n := 524289 + 2^h * 275414254593
    Odd n ∧ s2 n = 15 ∧ s2 (n^2) = 15 := by
  dsimp only
  have bound : (2 : ℕ)^59 ≤ 2^h := Nat.pow_le_pow_right (by decide) hh
  have h0 : 524289 < 2^h := lt_of_lt_of_le (by decide) bound
  have h1 : 524289^2 < 2^h := lt_of_lt_of_le (by decide) bound
  have h2 : 2*524289*275414254593 < 2^h := lt_of_lt_of_le (by decide) bound
  constructor
  · obtain ⟨t, ht⟩ : ∃ t, h=t+1 := ⟨h-1,by omega⟩
    refine ⟨262144+2^t*275414254593,?_⟩
    rw [ht,pow_succ]
    ring
  · exact ⟨(separated_weight h0).trans (by decide +kernel),
      (separated_square h1 h2).trans (by decide +kernel)⟩

theorem weight_fifteen_infinite : {n : ℕ | Odd n ∧ s2 n=15 ∧ s2 (n^2)=15}.Infinite :=
  pair_implies_infinite (a:=524289) (b:=275414254593)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end A261593Weight

#print axioms A261593Weight.weight_fifteen_infinite

#print axioms A261593Weight.fifteen_family

namespace A261593Weight

open OMA.S_oeis_a261593

private theorem ones (t : ℕ) : s2 (2^t-1)=t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show (2:ℕ)^(t+1)-1=1+2^1*(2^t-1) by
      have := Nat.two_pow_pos t
      rw [pow_succ]
      omega, separated_weight (by decide),ih]
    change 1+t=t+1
    omega

private def bits : List ℕ → ℕ
  | [] => 0
  | e::es => bits es + 2^e

private def Below (t : ℕ) : List ℕ → Prop
  | [] => True
  | e::es => e<t ∧ Below e es

private theorem bits_spec (es : List ℕ) (t : ℕ) (h : Below t es) :
    bits es<2^t ∧ s2 (bits es)=es.length := by
  induction es generalizing t with
  | nil => exact ⟨Nat.two_pow_pos _,rfl⟩
  | cons e es ih =>
    obtain ⟨he,hs⟩ := h
    obtain ⟨hn,hw⟩ := ih e hs
    change bits es + 2^e < 2^t ∧ s2 (bits es + 2^e) = es.length+1
    constructor
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show e+1≤t by omega)
      rw [pow_succ] at this
      omega
    · rw [show bits es + 2^e = bits es + 2^e*1 by simp, separated_weight hn, hw]
      rfl

private theorem pattern (es : List ℕ) (t : ℕ) (h : Below t es) :
    s2 (bits es)=es.length := (bits_spec es t h).2

-- Writing t=k+3 makes every digit position a linear polynomial in k.
def baseA (k : ℕ) := 1+2^(k*2+5)
def baseB (k : ℕ) := (1+2^(k+3))+2^(k*2+5)*((2^(k+3)-1)+2^(k*2+5))

private theorem identities (k : ℕ) :
    baseA k ^ 2 = bits [k*4+10,k*2+6,0] ∧
    baseA k * baseB k = bits [k*6+15,k*5+13,k*3+9,k+3,0] ∧
    baseB k ^ 2 = bits [k*8+20,k*7+19,k*4+12,k*4+11,k*4+10,k+4,0] := by
  simp only [baseA,baseB,bits,pow_add,pow_mul,pow_zero,zero_add]
  -- Replace the one subtraction before normalizing the polynomial identities.
  have hp := Nat.two_pow_pos k
  obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [hz]
  norm_num
  have hd : z.succ * 8 - 1 = 8*z+7 := by omega
  simp only [hd]
  constructor
  · ring
  constructor <;> ring


private theorem weight_small (e : ℕ) (h : 0<e) : s2 (1+2^e)=2 := by
  change s2 (bits [e,0])=2
  exact pattern _ (e+1) (by simp [Below,h])

theorem general_pair (k : ℕ) :
    s2 (baseA k)+s2 (baseB k)=k+8 ∧
    s2 (baseA k^2)+s2 (baseA k*baseB k)+s2 (baseB k^2)=15 := by
  have expo : k+3+1 ≤ k*2+5 := by omega
  have bound := Nat.pow_le_pow_right (by decide : 0<2) expo
  rw [pow_succ] at bound
  have hp : 1 < (2:ℕ)^(k+3) := Nat.one_lt_two_pow (by omega)
  have lo : 1+2^(k+3)<2^(k*2+5) := by omega
  have mid : 2^(k+3)-1<2^(k*2+5) := by omega
  obtain ⟨hx,hy,hz⟩ := identities k
  constructor
  · unfold baseA baseB
    rw [separated_weight lo,show 2^(k+3)-1+2^(k*2+5) = 2^(k+3)-1+2^(k*2+5)*1 by simp,
        separated_weight mid,ones,weight_small _ (by omega),weight_small _ (by omega)]
    change 2+(2+(k+3+1))=k+8
    omega
  · rw [hx,hy,hz]
    rw [pattern _ (k*4+11) (by simp [Below]; omega),
        pattern _ (k*6+16) (by simp [Below]; omega),
        pattern _ (k*8+21) (by simp [Below]; omega)]
    rfl

theorem square_fifteen (k : ℕ) :
    {n : ℕ | Odd n ∧ s2 n=k+8 ∧ s2 (n^2)=15}.Infinite := by
  obtain ⟨input,output⟩ := general_pair k
  let a := baseA k
  let b := baseB k
  have bpos : 0<b := by dsimp [b,baseB]; positivity
  have aodd : Odd a := by
    refine ⟨2^(k*2+4),?_⟩
    dsimp [a,baseA]
    rw [show k*2+5=(k*2+4)+1 by omega,pow_succ]
    omega
  apply Set.infinite_of_forall_exists_gt
  intro N
  let q := N+a+a^2+2*a*b
  let t := q+1
  have ht : t<2^t := Nat.lt_two_pow_self
  have h₁ : a<2^t := by dsimp [t,q] at *; omega
  have h₂ : a^2<2^t := by dsimp [t,q] at *; omega
  have h₃ : 2*a*b<2^t := by dsimp [t,q] at *; omega
  have hn : N<2^t := by dsimp [t,q] at *; omega
  have hm := Nat.mul_le_mul_left (2^t) (show 1≤b by omega)
  refine ⟨a+2^t*b,⟨?_,(separated_weight h₁).trans input,(separated_square h₂ h₃).trans output⟩,by omega⟩
  obtain ⟨m,am⟩ := aodd
  refine ⟨m+2^q*b,?_⟩
  rw [am,show t=q+1 from rfl,pow_succ]
  ring

end A261593Weight

#print axioms A261593Weight.square_fifteen
