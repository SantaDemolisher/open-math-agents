import A261593SupportBound
import Mathlib.Data.Finset.Sort

/-! Enumerating a small support from its least exponent zero. -/

namespace A261593Polynomial

theorem ordered_support {k : ℕ} (S : Finset ℕ) (hc : S.card=k+1) (hz : 0∈S) :
    ∃ x : Fin (k+1)→ℕ, StrictMono x ∧ x 0=0 ∧
      (∀ i, x i∈S) ∧ ∀ z∈S, ∃ i, x i=z := by
  let e := S.orderIsoOfFin hc
  let x : Fin (k+1)→ℕ := fun i => (e i).val
  have hm : StrictMono x := fun _ _ h => e.strictMono h
  have allx (z) (hz' : z∈S) : ∃ i, x i=z := by
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz'⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  obtain ⟨j,hj⟩ := allx 0 hz
  have Z := hm.monotone (Fin.zero_le j)
  exact ⟨x,hm,by omega,fun i => (e i).property,allx⟩

theorem support_3_ordered (S : Finset ℕ) (hc : S.card=3) (hz : 0∈S) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ S=([0,u,v] : List ℕ).toFinset := by
  obtain ⟨x,hx,hzero,hm,hs⟩ := ordered_support (k:=2) S hc hz
  refine ⟨x 1,x 2,by have H := hx (show (0 : Fin 3)<1 by decide); rwa [hzero] at H,hx (show (1 : Fin 3)<2 by decide),?_⟩
  ext z
  constructor
  · intro h
    obtain ⟨i,he⟩ := hs z h
    rw [←he]
    fin_cases i <;> simp [hzero]
  · intro h
    simp at h
    rcases h with rfl|rfl|rfl
    · exact hz
    · exact hm 1
    · exact hm 2

theorem support_4_ordered (S : Finset ℕ) (hc : S.card=4) (hz : 0∈S) :
    ∃ u v w : ℕ, 0 < u ∧ u < v ∧ v < w ∧ S=([0,u,v,w] : List ℕ).toFinset := by
  obtain ⟨x,hx,hzero,hm,hs⟩ := ordered_support (k:=3) S hc hz
  refine ⟨x 1,x 2,x 3,by have H := hx (show (0 : Fin 4)<1 by decide); rwa [hzero] at H,hx (show (1 : Fin 4)<2 by decide),hx (show (2 : Fin 4)<3 by decide),?_⟩
  ext z
  constructor
  · intro h
    obtain ⟨i,he⟩ := hs z h
    rw [←he]
    fin_cases i <;> simp [hzero]
  · intro h
    simp at h
    rcases h with rfl|rfl|rfl|rfl
    · exact hz
    · exact hm 1
    · exact hm 2
    · exact hm 3

theorem support_5_ordered (S : Finset ℕ) (hc : S.card=5) (hz : 0∈S) :
    ∃ u v w d : ℕ, 0 < u ∧ u < v ∧ v < w ∧ w < d ∧ S=([0,u,v,w,d] : List ℕ).toFinset := by
  obtain ⟨x,hx,hzero,hm,hs⟩ := ordered_support (k:=4) S hc hz
  refine ⟨x 1,x 2,x 3,x 4,by have H := hx (show (0 : Fin 5)<1 by decide); rwa [hzero] at H,hx (show (1 : Fin 5)<2 by decide),hx (show (2 : Fin 5)<3 by decide),hx (show (3 : Fin 5)<4 by decide),?_⟩
  ext z
  constructor
  · intro h
    obtain ⟨i,he⟩ := hs z h
    rw [←he]
    fin_cases i <;> simp [hzero]
  · intro h
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact hz
    · exact hm 1
    · exact hm 2
    · exact hm 3
    · exact hm 4

end A261593Polynomial

#print axioms A261593Polynomial.ordered_support
