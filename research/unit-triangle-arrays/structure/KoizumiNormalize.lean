import KoizumiEuclideanTransfer

namespace KoizumiNormalize
open KoizumiCornerBounds KoizumiEuclideanTransfer

theorem normalize (F : Finset Site) (N : ℕ)
    (ok : ∀ a∈F, ∀ b∈F, ∀ c∈F, 4*diameterSq a b c < (|det a b c|-2*(N:ℤ))^2) :
    ∃ G : Finset Site, G.card=F.card ∧
      (∀ a∈G, |a.1|≤(N:ℤ) ∧ |a.2|≤(N:ℤ)) ∧
      ∀ a∈G, ∀ b∈G, ∀ c∈G, 4*diameterSq a b c < (|det a b c|-2*(N:ℤ))^2 := by
  classical
  rcases F.eq_empty_or_nonempty with eq|ne
  · exact ⟨F,rfl,by simp [eq],ok⟩
  obtain ⟨o,ho⟩ := ne
  let G := F.image (fun p => p-o)
  have card : G.card=F.card := Finset.card_image_of_injective _ (fun _ _ eq => by simpa using congrArg (fun z : Site => z+o) eq)
  have pos (x y : ℤ) (hs : (x-y)^2 < (N:ℤ)^2) : |x-y|≤(N:ℤ) := by
    by_contra! hn
    have sqh := mul_self_lt_mul_self (Int.natCast_nonneg N) hn
    rw [←sq,←sq,sq_abs] at sqh
    omega
  refine ⟨G,card,?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    have gap := ok o ho o ho a ha
    have d₀ : det o o a=0 := by simp [det]
    rw [d₀,abs_zero,zero_sub,neg_sq] at gap
    have le : distanceSq o a ≤ diameterSq o o a :=
      (le_max_left ..).trans (le_max_right ..)
    unfold distanceSq at le
    exact ⟨pos _ _ (by nlinarith [sq_nonneg (o.2-a.2)]),
      pos _ _ (by nlinarith [sq_nonneg (o.1-a.1)])⟩
  · intro a ha b hb c hc
    obtain ⟨A,hA,ea⟩ := Finset.mem_image.mp ha
    obtain ⟨B,hB,eb⟩ := Finset.mem_image.mp hb
    obtain ⟨C,hC,ec⟩ := Finset.mem_image.mp hc
    rw [←ea,←eb,←ec]
    have diff (x y z : ℤ) : (x-z)-(y-z)=x-y := by ring
    simpa [diameterSq,distanceSq,det,diff] using ok A hA B hB C hC

end KoizumiNormalize
