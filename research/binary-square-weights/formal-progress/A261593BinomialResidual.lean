import A261593TrinomialHigh
import A261593TrinomialSmall
import A261593SupportEnumeration
import A261593CarryForest

/-! Complete exclusion of the remaining binomial/trinomial branch. -/

namespace A261593Residual

open OMA.S_oeis_a261593 A261593Weight A261593Carry A261593Polynomial

theorem odd_weight_three_form {n : ℕ} (ho : Odd n) (hw : s2 n=3) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ n=1+2^u+2^v := by
  let S := n.bitIndices.toFinset
  have card : S.card=3 := (List.toFinset_card_of_nodup Nat.bitIndices_nodup).trans ((weight_bit_indices n).symm.trans hw)
  have hz : 0∈S := List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr
    (Nat.mod_two_eq_one_iff_testBit_zero.mp (Nat.odd_iff.mp ho)))
  obtain ⟨u,v,hu,hv,he⟩ := support_3_ordered S card hz
  refine ⟨u,v,hu,hv,?_⟩
  calc
    n = ∑ i ∈ S, 2^i := (Finset.sum_toFinset_bitIndices_two_pow n).symm
    _ = _ := by
      rw [he,List.sum_toFinset _ (show ([0,u,v] : List ℕ).Nodup by simp [List.nodup_cons]; omega)]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pow_zero,add_zero]
      omega

theorem binomial_eight_residual {h b : ℕ} (hh : 2≤h) (hb : Odd b) (wb : s2 b=8)
    (wv : s2 ((2^h+1)*b)=3) : s2 (b^2)≠4 := by
  have ho : Odd (2^h+1) := by
    refine ⟨2^(h-1),?_⟩
    rw [show (2:ℕ)^h=2^(h-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤h)]]
    ring
  obtain ⟨u,v,hu,huv,he⟩ := odd_weight_three_form (ho.mul hb) wv
  exact trinomial_small_exclusion hh (trinomial_eight_root_exponent hh hu huv he wb) hu huv he wb

theorem binomial_square_weight {h : ℕ} (hh : 2≤h) : s2 ((2^h+1)^2)=3 := by
  have U := weight_of_distinct_powers [0,h+1,h+h] (by simp [List.nodup_cons]; omega)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,pow_zero,List.length_cons,List.length_nil] at U
  rw [show ((2:ℕ)^h+1)^2=1+(2^(h+1)+2^(h+h)) by rw [pow_succ (2:ℕ) h,pow_add]; ring]
  exact U

end A261593Residual

#print axioms A261593Residual.binomial_eight_residual
#print axioms A261593Residual.binomial_square_weight
