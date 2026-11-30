import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Four and five strictly increasing slopes with a small sumset. -/

namespace A261593Weight

def supportSums (s : List ℕ) : Finset ℕ := (s.flatMap fun x => s.map (x + ·)).toFinset

private theorem mem_supportSums {s : List ℕ} {x y : ℕ} (hx : x∈s) (hy : y∈s) :
    x+y∈supportSums s := by
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)

private theorem excess4_2 {a b c : ℕ}
    (hc : (supportSums [0, a, b, c]).card≤8)
    (hnd : ([0, a, b, c, (a + b), (a + c), (b + b), (b + c), (c + c)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, (a + b), (a + c), (b + b), (b + c), (c + c)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c]) := by
    intro x hx
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=b) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=c) (y:=c) (by simp) (by simp))
  have hbound := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hnd] at hbound
  change 9 ≤ _ at hbound
  omega

private theorem excess4_4 {a b c : ℕ}
    (hc : (supportSums [0, a, b, c]).card≤8)
    (hnd : ([0, a, b, c, (a + a), (a + b), (a + c), (b + c), (c + c)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, (a + a), (a + b), (a + c), (b + c), (c + c)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c]) := by
    intro x hx
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=c) (y:=c) (by simp) (by simp))
  have hbound := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hnd] at hbound
  change 9 ≤ _ at hbound
  omega

private theorem excess4_5 {a b c : ℕ}
    (hc : (supportSums [0, a, b, c]).card≤8)
    (hnd : ([0, a, b, (a + a), (a + b), (a + c), (b + b), (b + c), (c + c)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, (a + a), (a + b), (a + c), (b + b), (b + c), (c + c)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c]) := by
    intro x hx
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=b) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c]) (x:=c) (y:=c) (by simp) (by simp))
  have hbound := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hnd] at hbound
  change 9 ≤ _ at hbound
  omega

theorem four_support_shapes {a b c : ℕ}
    (h0 : 0<a) (h1 : a<b) (h2 : b<c)
    (hc : (supportSums [0, a, b, c]).card≤8) :
    (b=2*a ∧ c=3*a) ∨ (b=2*a ∧ c=4*a) ∨ (a=2*(b-a) ∧ b=3*(b-a) ∧ c=4*(b-a)) := by
  by_cases h0_0 : b = (a + a)
  ·
    by_cases h1_0 : c = (a + b)
    ·
      omega
    ·
      by_cases h1_1 : c = (b + b)
      ·
        omega
      ·
        exfalso
        apply excess4_2 hc
        simp [List.nodup_cons]
        omega
  ·
    by_cases h0_1 : (a + c) = (b + b)
    ·
      by_cases h1_0 : b = (a + a)
      ·
        omega
      ·
        by_cases h1_1 : c = (a + a)
        ·
          omega
        ·
          exfalso
          apply excess4_4 hc
          simp [List.nodup_cons]
          omega
    ·
      exfalso
      apply excess4_5 hc
      simp [List.nodup_cons]
      omega

private theorem excess5_2 {a b c d : ℕ}
    (hc : (supportSums [0, a, b, c, d]).card≤10)
    (hnd : ([0, a, b, c, d, (a + c), (a + d), (b + c), (b + d), (c + d), (d + d)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, d, (a + c), (a + d), (b + c), (b + d), (c + d), (d + d)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c, d]) := by
    intro x hx
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=d) (y:=d) (by simp) (by simp))
  have hbound := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hnd] at hbound
  change 11 ≤ _ at hbound
  omega

private theorem excess5_3 {a b c d : ℕ}
    (hc : (supportSums [0, a, b, c, d]).card≤10)
    (hnd : ([0, a, b, c, (a + a), (a + c), (b + b), (b + c), (b + d), (c + d), (d + d)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, (a + a), (a + c), (b + b), (b + c), (b + d), (c + d), (d + d)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c, d]) := by
    intro x hx
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=d) (y:=d) (by simp) (by simp))
  have hbound := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hnd] at hbound
  change 11 ≤ _ at hbound
  omega

private theorem excess5_5 {a b c d : ℕ}
    (hc : (supportSums [0, a, b, c, d]).card≤10)
    (hnd : ([0, a, b, c, d, (a + b), (a + c), (a + d), (b + d), (c + d), (d + d)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, d, (a + b), (a + c), (a + d), (b + d), (c + d), (d + d)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c, d]) := by
    intro x hx
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=d) (y:=d) (by simp) (by simp))
  have hbound := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hnd] at hbound
  change 11 ≤ _ at hbound
  omega

private theorem excess5_6 {a b c d : ℕ}
    (hc : (supportSums [0, a, b, c, d]).card≤10)
    (hnd : ([0, a, b, (a + b), (a + c), (a + d), (b + b), (b + d), (c + c), (c + d), (d + d)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, (a + b), (a + c), (a + d), (b + b), (b + d), (c + c), (c + d), (d + d)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c, d]) := by
    intro x hx
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=d) (y:=d) (by simp) (by simp))
  have hbound := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hnd] at hbound
  change 11 ≤ _ at hbound
  omega

private theorem excess5_7 {a b c d : ℕ}
    (hc : (supportSums [0, a, b, c, d]).card≤10)
    (hnd : ([0, a, b, c, (a + b), (a + c), (a + d), (b + c), (b + d), (c + d), (d + d)] : List ℕ).Nodup) : False := by
  have hs : ([0, a, b, c, (a + b), (a + c), (a + d), (b + c), (b + d), (c + d), (d + d)] : List ℕ).toFinset ⊆ (supportSums [0, a, b, c, d]) := by
    intro x hx
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with he | he | he | he | he | he | he | he | he | he | he
    all_goals rw [he]
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=0) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=a) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=0) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=b) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=a) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=c) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=b) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=c) (y:=d) (by simp) (by simp))
    · simpa only [zero_add] using (mem_supportSums (s:=[0, a, b, c, d]) (x:=d) (y:=d) (by simp) (by simp))
  have hbound := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hnd] at hbound
  change 11 ≤ _ at hbound
  omega

theorem five_support_shapes {a b c d : ℕ}
    (h0 : 0<a) (h1 : a<b) (h2 : b<c) (h3 : c<d)
    (hc : (supportSums [0, a, b, c, d]).card≤10) :
    (b=2*a ∧ c=3*a ∧ d=4*a) ∨ (b=2*a ∧ c=3*a ∧ d=5*a) ∨
      (a=2*(b-a) ∧ b=3*(b-a) ∧ c=4*(b-a) ∧ d=5*(b-a)) := by
  by_cases h0_0 : c = (a + b)
  ·
    by_cases h1_0 : b = (a + a)
    ·
      by_cases h2_0 : d = (a + c)
      ·
        omega
      ·
        by_cases h2_1 : d = (b + c)
        ·
          omega
        ·
          exfalso
          apply excess5_2 hc
          simp [List.nodup_cons]
          omega
    ·
      exfalso
      apply excess5_3 hc
      simp [List.nodup_cons]
      omega
  ·
    by_cases h0_1 : (a + d) = (b + c)
    ·
      by_cases h1_0 : (a + c) = (b + b)
      ·
        by_cases h2_0 : c = (a + b)
        ·
          omega
        ·
          by_cases h2_1 : d = (a + b)
          ·
            omega
          ·
            exfalso
            apply excess5_5 hc
            simp [List.nodup_cons]
            omega
      ·
        exfalso
        apply excess5_6 hc
        simp [List.nodup_cons]
        omega
    ·
      exfalso
      apply excess5_7 hc
      simp [List.nodup_cons]
      omega

end A261593Weight

#print axioms A261593Weight.four_support_shapes
#print axioms A261593Weight.five_support_shapes
