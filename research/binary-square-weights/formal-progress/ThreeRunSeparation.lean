import MersenneProducts
namespace FourteenRuns
open A261593Weight OMA.S_oeis_a261593

private theorem raw_bound {x y : ℕ} (hx : x≤16384) (hy : y≤16384) :
    8*(x*y)<4294967296 := by
  have h := Nat.mul_le_mul hx hy
  omega

/-- For three sufficiently separated 14-bit blocks, only the central two
square terms can overlap. Four outer weights and a positive middle survive. -/
theorem four_outer {A B C p g : ℕ} (ap : 0<A) (bp : 0<B) (cp : 0<C)
    (a : A≤16384) (b : B≤16384) (c : C≤16384) (hp : 32≤p) (hg : 32≤g) :
    s2 (A^2)+s2 (A*B)+s2 (B*C)+s2 (C^2)+1 ≤
      s2 ((A+2^p*(B+2^g*C))^2) := by
  let M := (2:ℕ)^p
  let N := (2:ℕ)^g
  have m : 4294967296≤M := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hp
  have n : 4294967296≤N := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hg
  have mp : 0<M := by omega
  have np : 0<N := by omega
  have aa := raw_bound a a
  have ab := raw_bound a b
  have ac := raw_bound a c
  have bb := raw_bound b b
  have bc := raw_bound b c
  let θ := A^2+M*(2*A*B)+M^2*B^2+(M*N)*(2*A*C)
  have mn : M≤M*N := by simpa using Nat.mul_le_mul_left M (show 1≤N by omega)
  have many : M≤M^2*N := by
    have := Nat.mul_le_mul_right (M*N) (show 1≤M by omega)
    nlinarith only [mn,this]
  have bound : θ<2^(p+p+g) := by
    change θ < 2^(p+p+g)
    rw [pow_add,pow_add]
    change θ < M*M*N
    have h1 : 4*(A*A)<M^2*N := by omega
    have h2 := Nat.mul_lt_mul_of_pos_left (show 8*(A*B)<M*N by omega) mp
    have h3 := Nat.mul_lt_mul_of_pos_left (show 4*(B*B)<N by omega) (Nat.mul_pos mp mp)
    have h4 := Nat.mul_lt_mul_of_pos_left (show 8*(A*C)<M by omega) (Nat.mul_pos mp np)
    dsimp only [θ]
    nlinarith only [h1,h2,h3,h4]
  have low : A^2<2^p := by change A^2<M; rw [pow_two]; omega
  have center : ∃ e Z : ℕ, 0<Z ∧ 2*(A*B)<2^e ∧ θ=A^2+2^p*(2*(A*B)+2^e*Z) := by
    rcases le_total p g with le|le
    · have eq : N=M*2^(g-p) := by dsimp [N,M]; rw [←pow_add]; congr 1; omega
      refine ⟨p,B^2+2*A*C*2^(g-p),by positivity,?_,?_⟩
      · change 2*(A*B)<M; omega
      · change θ=A^2+M*(2*(A*B)+M*(B^2+2*A*C*2^(g-p)))
        unfold θ; rw [eq]; ring
    · have eq : M=N*2^(p-g) := by dsimp [M,N]; rw [←pow_add]; congr 1; omega
      refine ⟨g,2^(p-g)*B^2+2*A*C,by positivity,?_,?_⟩
      · change 2*(A*B)<N; omega
      · change θ=A^2+M*(2*(A*B)+N*(2^(p-g)*B^2+2*A*C))
        unfold θ; rw [eq]; ring
  obtain ⟨e,Z,zpos,separate,hte⟩ := center
  have zweight : 0<s2 Z := by
    have h := (weight_zero_iff Z).mp
    omega
  have eq : (A+2^p*(B+2^g*C))^2 = θ+2^(p+p+g)*(2*(B*C)+2^g*C^2) := by
    unfold θ M N
    rw [pow_add (2:ℕ) (p+p) g,pow_add (2:ℕ) p p]
    ring
  have upper : 2*(B*C)<2^g := by change 2*(B*C)<N; omega
  rw [eq,separated_weight bound,separated_weight upper,hte,separated_weight low,
    separated_weight separate,double_weight,double_weight]
  omega

theorem no_wide_three_runs {u v w p g : ℕ} (hu : 0<u) (hv : 0<v) (hw : 0<w)
    (wt : u+v+w=14) (hp : 32≤p) (hg : 32≤g) :
    14<s2 ((ones u+2^p*(ones v+2^g*ones w))^2) := by
  have bounds (t : ℕ) (ht : t≤14) : ones t ≤ 16384 := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) ht
    unfold ones; omega
  have pos (t : ℕ) (ht : 0<t) : 0<ones t := by
    have h := Nat.one_lt_two_pow (by omega : t≠0)
    unfold ones; omega
  have L := four_outer (pos _ hu) (pos _ hv) (pos _ hw) (bounds _ (by omega))
    (bounds _ (by omega)) (bounds _ (by omega)) hp hg
  rw [ones_square hu,ones_square hw,ones_product hu hv,ones_product hv hw] at L
  omega

end FourteenRuns
#print axioms FourteenRuns.no_wide_three_runs
