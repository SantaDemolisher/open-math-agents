import KoizumiMaximum

namespace KoizumiCorollaries
open Filter KoizumiLimit
open scoped Topology

theorem cofinal_iff (B : ENNReal) :
    continuum≤B ↔ ∀ k : ℕ, ∃ N≥k, ratio N≤B := by
  constructor
  · intro h k
    exact ⟨max k 1,le_max_left ..,(finite_le_continuum (by omega)).trans h⟩
  · intro h
    by_contra! lt
    have tail := (tendsto_order.mp tendsto_ratio).1 B lt
    obtain ⟨k,hk⟩ := eventually_atTop.mp tail
    obtain ⟨N,hN,bound⟩ := h k
    exact (not_lt_of_ge bound) (hk N hN)

theorem all_scales_supremum : (⨆ N : ℕ, ratio (N+1))=continuum := by
  apply le_antisymm
  · exact iSup_le (fun N => finite_le_continuum (Nat.succ_pos N))
  · apply (cofinal_iff _).mpr
    intro k
    exact ⟨k+1,by omega,le_iSup (fun N : ℕ => ratio (N+1)) k⟩

end KoizumiCorollaries
