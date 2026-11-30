import A261593FourteenPowers

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

set_option maxRecDepth 12000 in
set_option maxHeartbeats 300000 in
private theorem no_complements : ∀ a : Fin 2048,
    let b:=2048-(a:ℕ)
    Odd (a:ℕ) → Odd b → 1 < s2 (a:ℕ) → 1 < s2 b →
      s2 ((a:ℕ)^2)+s2 ((a:ℕ)*b)≠7 := by decide +kernel

theorem one_middle_not_simple {a b : ℕ} (oa : Odd a) (ob : Odd b)
    (wa : 1 < s2 a) (wb : 1 < s2 b) (input : s2 a+s2 b=12)
    (outer : s2 (a^2)+s2 (a*b)=7) : s2 (a+b)≠1 := by
  intro one
  obtain ⟨t,e⟩ := (weight_one_iff _).mp one
  have pos : 0 < b := by have := Nat.odd_iff.mp ob; omega
  have eq := complement_weight_equation pos e
  have := weight_pred_of_odd ob
  have ht : t=11 := by omega
  rw [ht] at e
  norm_num at e
  have hb : 2048-a=b := by omega
  exact no_complements ⟨a,by omega⟩ oa (by simpa only [hb] using ob)
    wa (by simpa only [hb] using wb) (by simpa only [hb] using outer)

end A261593Fourteen
#print axioms A261593Fourteen.one_middle_not_simple
