import A261593ThreeAP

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
