import A261593WeightBounds
import Mathlib.Combinatorics.Colex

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

private theorem distinct_or_split {α : Type*} (f : α→ℕ) (L : List α)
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

private theorem normalize (E : ι→ℕ) (ts : List (Tree ι)) (ht : ∀ t∈ts, t.valid E) :
    ∃ us : List (Tree ι), (us.flatMap Tree.labels).Perm (ts.flatMap Tree.labels) ∧
      (∀ t∈us, t.valid E) ∧ (us.map (Tree.exponent E)).Nodup := by
  generalize H : ts.length=n
  induction n using Nat.strong_induction_on generalizing ts with
  | h n ih =>
    by_cases hn : (ts.map (Tree.exponent E)).Nodup
    · exact ⟨ts,List.Perm.refl _,ht,hn⟩
    obtain ⟨a,b,tail,hp,he⟩ := distinct_or_split _ _ hn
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

private theorem forest_value (E : ι→ℕ) (ts : List (Tree ι)) (ht : ∀ t∈ts, t.valid E) :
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
  rw [←H,forest_value E ts ht,weight_of_distinct_powers _ hn,List.length_map]

theorem weight_iff_carry_forest (E : ι→ℕ) (L : List ι) (k : ℕ) :
    s2 ((L.map fun i => (2:ℕ)^(E i)).sum)=k ↔
      ∃ ts : List (Tree ι), (ts.flatMap Tree.labels).Perm L ∧
        (∀ t∈ts, t.valid E) ∧ (ts.map (Tree.exponent E)).Nodup ∧ ts.length=k := by
  constructor
  · intro H
    obtain ⟨ts,hp,ht,hn⟩ := normalize E (L.map Tree.leaf) (by
      intro t hmem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmem
      trivial)
    have hl : (ts.flatMap Tree.labels).Perm L := by simpa [List.flatMap_map,Tree.labels] using hp
    exact ⟨ts,hl,ht,hn,(forest_weight E hl ht hn).symm.trans H⟩
  · rintro ⟨ts,hp,ht,hn,rfl⟩
    exact forest_weight E hp ht hn

end A261593Carry

#print axioms A261593Carry.weight_of_distinct_powers
#print axioms A261593Carry.weight_iff_carry_forest
