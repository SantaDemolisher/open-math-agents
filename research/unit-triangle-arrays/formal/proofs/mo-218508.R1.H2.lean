import OMAReductions.R_mo_218508_R1

open Set Metric
open OMA.S_mo_218508

private theorem nearRat (x : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ q : ℚ, dist x (q : ℝ) < e := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x + e by linarith)
  exact ⟨q, by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith⟩

theorem OMA.solution : OMA.R_mo_218508_R1.H2 := by
  intro K compactK avoid
  classical
  let V := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)
  let f : V → ℝ := fun t => |cross t.1 t.2.1 t.2.2| / 2
  have cf : Continuous f := by unfold f cross; fun_prop
  have thin : (K ×ˢ (K ×ˢ K)) ⊆ {t : V | f t ≠ 1} :=
    fun t ht => avoid t.1 ht.1 t.2.1 ht.2.1 t.2.2 ht.2.2
  obtain ⟨δ,hδ,safe⟩ := (compactK.prod (compactK.prod compactK)).exists_thickening_subset_open
    (isOpen_ne_fun cf continuous_const) thin
  obtain ⟨e,he,heδ⟩ := exists_rat_btwn (show (0:ℝ) < δ/3 by positivity)
  have radius : (0:ℚ) < e := by exact_mod_cast he
  have approx (z : K) : ∃ a : ℚ × ℚ,
      dist (z : ℝ × ℝ) ((a.1 : ℝ),(a.2 : ℝ)) < (e:ℝ) := by
    obtain ⟨u,hu⟩ := nearRat z.val.1 he
    obtain ⟨v,hv⟩ := nearRat z.val.2 he
    exact ⟨(u,v), by rw [Prod.dist_eq]; exact max_lt hu hv⟩
  choose a close using approx
  let center (b : ℚ × ℚ) : ℝ × ℝ := ((b.1:ℝ),(b.2:ℝ))
  have cover : K ⊆ ⋃ z : K, ball (center (a z)) (e:ℝ) :=
    fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, close ⟨z,hz⟩⟩
  obtain ⟨T,hT⟩ := compactK.elim_finite_subcover _ (fun _ => isOpen_ball) cover
  let F := T.image a
  let U := ⋃ b ∈ F, closedBall (center b) (e:ℝ)
  have near {p : ℝ × ℝ} (hp : p ∈ U) : ∃ x ∈ K, dist p x < δ := by
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    obtain ⟨hb,hp'⟩ := mem_iUnion.mp hb
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hb
    refine ⟨z.val,z.property,?_⟩
    have h1 : dist p (center (a z)) ≤ (e:ℝ) := hp'
    have h2 : dist (center (a z)) z.val < (e:ℝ) := (dist_comm _ _).trans_lt (close z)
    linarith [dist_triangle p (center (a z)) z.val]
  refine ⟨F,e,radius,?_,?_⟩
  · intro p hp
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hT hp)
    obtain ⟨hz,hz'⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨a z, mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ hz,
      ball_subset_closedBall hz'⟩⟩
  · intro p hp q hq r hr
    obtain ⟨x,hx,hpx⟩ := near hp
    obtain ⟨y,hy,hqy⟩ := near hq
    obtain ⟨z,hz,hrz⟩ := near hr
    apply safe (show (p,q,r) ∈ thickening δ (K ×ˢ (K ×ˢ K)) from ?_)
    exact mem_thickening_iff.mpr ⟨(x,y,z),⟨hx,hy,hz⟩,
      by rw [Prod.dist_eq]; exact max_lt hpx (by rw [Prod.dist_eq]; exact max_lt hqy hrz)⟩
