import A261593FourteenAP

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

def clip (L : ℕ) (z : ℤ) : ℤ := if z< -(L:ℤ) then -(L:ℤ) else if (L:ℤ) < z then L else z

private theorem clip_props (L : ℕ) (z : ℤ) :
    -(L:ℤ) ≤ clip L z ∧ clip L z ≤ L ∧ (clip L z≠ -(L:ℤ) → clip L z ≤ z) ∧
    (clip L z≠L → z ≤ clip L z) := by
  unfold clip
  split <;> (try split) <;> omega

private theorem right_tail {L x y : ℕ} {z : ℤ} (hy : y < 2^L) (hz : (L:ℤ) ≤ z) :
    shiftWeight x y z=s2 x+s2 y := by
  have h : L ≤ z.toNat := by omega
  have neg : (-z).toNat=0 := by omega
  have cut := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h)
  rw [shiftWeight,neg,pow_zero,one_mul,add_comm, separated_weight cut,add_comm]

private theorem left_tail {L x y : ℕ} {z : ℤ} (hx : x < 2^L) (hz : z≤ -(L:ℤ)) :
    shiftWeight x y z=s2 x+s2 y := by
  have h : L ≤ (-z).toNat := by omega
  have zero : z.toNat=0 := by omega
  have cut := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h)
  rw [shiftWeight,zero,pow_zero,one_mul,separated_weight cut]

theorem clip_weight {L x y : ℕ} (hx : x < 2^L) (hy : y < 2^L) (z : ℤ) :
    shiftWeight x y (clip L z)=shiftWeight x y z := by
  unfold clip
  split
  · rw [left_tail hx (by omega),left_tail hx (by omega)]
  · split
    · rw [right_tail hy (by omega),right_tail hy (by omega)]
    · rfl

def edgeOK (L : ℕ) (u v z : ℤ) : Prop :=
  (u= -(L:ℤ) ∨ v= -(L:ℤ) ∨ z= -(L:ℤ) ∨ u+v+z≤ -2) ∧
  (u=L ∨ v=L ∨ z=L ∨ -2 ≤ u+v+z)

instance (L : ℕ) (u v z : ℤ) : Decidable (edgeOK L u v z) := by unfold edgeOK; infer_instance

private theorem compatible_clip {u v z : ℤ} (eq : u+v+z= -2) (L : ℕ) :
    edgeOK L (clip L u) (clip L v) (clip L z) := by
  have hu := clip_props L u
  have hv := clip_props L v
  have hz := clip_props L z
  unfold edgeOK
  omega

/-- Enumerate clipped displacement triples. Edge flags retain both unbounded tails. -/
def slotCheck (L A B C D : ℕ) : Bool :=
  let cells := (List.range (2*L+1)).map fun (n : ℕ) => (n:ℤ)-L
  cells.all fun u => cells.all fun v => cells.all fun z =>
    decide (edgeOK L u v z → outerWeight A B C D+mixedWeight A B C D u v z≠14)

theorem slotCheck_sound {L A B C D : ℕ}
    (h1 : B^2 < 2^L) (h2 : A*C < 2^L) (h3 : A*D < 2^L) (h4 : B*C < 2^L)
    (h5 : C^2 < 2^L) (h6 : B*D < 2^L) (tab : slotCheck L A B C D=true) :
    ¬compatible A B C D := by
  rintro ⟨u,v,z,eq,budget⟩
  let cells := (List.range (2*L+1)).map fun (n : ℕ) => (n:ℤ)-L
  have mem (t : ℤ) : clip L t ∈ cells := by
    have bounds := clip_props L t
    apply List.mem_map.mpr
    refine ⟨(clip L t+L).toNat, List.mem_range.mpr (by omega), ?_⟩
    omega
  change cells.all _=true at tab
  have row := List.all_eq_true.mp tab (clip L u) (mem u)
  have col := List.all_eq_true.mp row (clip L v) (mem v)
  have entry := List.all_eq_true.mp col (clip L z) (mem z)
  have done := (of_decide_eq_true entry) (compatible_clip eq L)
  unfold mixedWeight at done
  rw [clip_weight h1 h2,clip_weight h3 h4,clip_weight h5 h6] at done
  exact done budget


def slotFloor (x y L k : ℕ) : Bool :=
  (List.range (2*L+1)).all fun i => decide (k ≤ shiftWeight x y ((i:ℤ)-L))

theorem slotFloor_sound {x y L k : ℕ} (hx : x < 2^L) (hy : y < 2^L)
    (cert : slotFloor x y L k=true) (u : ℤ) : k ≤ shiftWeight x y u := by
  have h := clip_props L u
  let i := (clip L u+L).toNat
  have hi : i < 2*L+1 := by dsimp [i]; omega
  have eq : (i:ℤ)-L=clip L u := by dsimp [i]; omega
  have hit := of_decide_eq_true (List.all_eq_true.mp cert i (List.mem_range.mpr hi))
  change k ≤ shiftWeight x y ((i:ℤ)-L) at hit
  rwa [eq,clip_weight hx hy] at hit

theorem independent_floors {A B C D L m n r : ℕ}
    (h1 : B^2 < 2^L) (h2 : A*C < 2^L) (h3 : A*D < 2^L) (h4 : B*C < 2^L)
    (h5 : C^2 < 2^L) (h6 : B*D < 2^L)
    (M : slotFloor (B^2) (A*C) L m=true) (N : slotFloor (A*D) (B*C) L n=true)
    (R : slotFloor (C^2) (B*D) L r=true) (excess : 14 < outerWeight A B C D+m+n+r) :
    ¬compatible A B C D := by
  rintro ⟨u,v,z,_,budget⟩
  have hu := slotFloor_sound h1 h2 M u
  have hv := slotFloor_sound h3 h4 N v
  have hz := slotFloor_sound h5 h6 R z
  unfold mixedWeight at budget
  omega


def minSlot (x y L : ℕ) : ℕ :=
  ((List.range (2*L+1)).map fun (i : ℕ) => shiftWeight x y ((i:ℤ)-L)).foldr min (s2 x+s2 y)

private theorem foldr_min_le (l : List ℕ) (x init : ℕ) (h : x∈l) : l.foldr min init ≤ x := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih h)

theorem minSlot_cert (x y L : ℕ) : slotFloor x y L (minSlot x y L)=true := by
  unfold slotFloor
  apply List.all_eq_true.mpr
  intro i hi
  apply decide_eq_true
  apply foldr_min_le
  exact List.mem_map.mpr ⟨i,hi,rfl⟩

def terminal (L A B C D : ℕ) : Bool :=
  decide (B^2 < 2^L ∧ A*C < 2^L ∧ A*D < 2^L ∧ B*C < 2^L ∧ C^2 < 2^L ∧ B*D < 2^L ∧
    14 < outerWeight A B C D+minSlot (B^2) (A*C) L+minSlot (A*D) (B*C) L+minSlot (C^2) (B*D) L)

theorem terminal_sound {L A B C D : ℕ} (tab : terminal L A B C D=true) : ¬compatible A B C D := by
  unfold terminal at tab
  obtain ⟨h1,h2,h3,h4,h5,h6,excess⟩ := of_decide_eq_true tab
  exact independent_floors h1 h2 h3 h4 h5 h6 (minSlot_cert _ _ _) (minSlot_cert _ _ _)
    (minSlot_cert _ _ _) excess

end A261593Fourteen
#print axioms A261593Fourteen.slotCheck_sound
