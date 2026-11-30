import RunFamily0
import RunFamily1
import RunFamily2
namespace FourRunFamily
open TwoRuns A261593Weight OMA.S_oeis_a261593

def PairAt (k : ℕ) : Prop :=
  ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a+b+c+d=k ∧
    s2 (number a b 1 ^2)+s2 (number a b 1*number c d 1)+s2 (number c d 1 ^2)=k

set_option maxRecDepth 16384
private theorem small (k : ℕ) (lo : k=12 ∨ k=16 ∨ 18≤k) (hi : k≤36) : PairAt k := by
  have cases : k=12 ∨ k=16 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 ∨ k=27 ∨ k=28 ∨ k=29 ∨ k=30 ∨ k=31 ∨ k=32 ∨ k=33 ∨ k=34 ∨ k=35 ∨ k=36 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨4,2,4,2,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨4,2,7,3,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨6,3,6,3,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨5,2,8,4,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨5,3,9,3,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨6,4,7,4,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨5,3,10,4,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨6,3,10,4,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨5,3,9,7,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨6,3,11,5,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨5,3,10,8,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨6,3,10,8,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨6,4,13,5,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨6,3,11,9,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨7,3,11,9,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨6,4,12,9,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨7,3,12,10,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨6,4,13,10,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨6,4,13,11,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨8,3,13,11,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  · exact ⟨7,4,14,11,by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩

theorem pair_all (k : ℕ) (hk : k=12 ∨ k=16 ∨ 18≤k) : PairAt k := by
  by_cases sm : k≤36
  · exact small k hk sm
  have residues : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases residues with h|h|h
  · let n := (k-9)/3
    have hn : 6≤n := by dsimp [n];omega
    have eq : 3*n+9=k := by dsimp [n];omega
    exact ⟨n,3,n+4,n+2,by omega,by decide,by omega,by omega,by omega,(law0 n hn).trans eq⟩
  · let n := (k-16)/3
    have hn : 7≤n := by dsimp [n];omega
    have eq : 3*n+16=k := by dsimp [n];omega
    exact ⟨n,4,n+7,n+5,by omega,by decide,by omega,by omega,by omega,(law1 n hn).trans eq⟩
  · let n := (k-11)/3
    have hn : 6≤n := by dsimp [n];omega
    have eq : 3*n+11=k := by dsimp [n];omega
    exact ⟨n,3,n+5,n+3,by omega,by decide,by omega,by omega,by omega,(law2 n hn).trans eq⟩

/-- The low and high factors each have two runs separated by one zero.
The last inequality on h places at least one zero between the two factors. -/
theorem four_run_family (k : ℕ) (hk : k=12 ∨ k=16 ∨ 18≤k) :
    ∃ a b c d H : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
    ∀ h≥H, a+b+1<h ∧
      let n := number a b 1+2^h*number c d 1
      s2 n=k ∧ s2 (n^2)=k := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,eq,w⟩ := pair_all k hk
  let X := number a b 1
  let Y := number c d 1
  refine ⟨a,b,c,d,X+X^2+2*X*Y+a+b+2,ha,hb,hc,hd,?_⟩
  intro h bound
  have pow : h<(2:ℕ)^h := Nat.lt_two_pow_self
  refine ⟨by omega,?_,?_⟩
  · change s2 (X+2^h*Y)=k
    rw [separated_weight (by omega : X<2^h)]
    exact (congrArg₂ (·+·) (input_weight a b 1) (input_weight c d 1)).trans (by omega)
  · exact (separated_square (by omega : X^2<2^h) (by omega : 2*X*Y<2^h)).trans w
end FourRunFamily
#print axioms FourRunFamily.four_run_family
