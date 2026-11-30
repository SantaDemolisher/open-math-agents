import A261593FourteenAP
import A261593WeightBounds

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

private theorem odd_weight (t : ℕ) : s2 (2*t+1)=s2 t+1 := by
  have w := separated_weight (y:=t) (show 1 < 2^1 by decide)
  simpa only [pow_one,add_comm 1 (2*t),show s2 1=1 by decide,add_comm 1 (s2 t)] using w

/-- The three possible carries into a binary block when multiplying by 3. -/
private theorem triple_carries (t : ℕ) :
    s2 t ≤ s2 (t+1)+s2 (3*t) ∧ s2 t ≤ s2 (t+1)+s2 (3*t+1) ∧
    s2 t+1 ≤ s2 (t+1)+s2 (3*t+2) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases zero : t=0
    · subst t; decide
    let q := t/2
    have de : t=2*q ∨ t=2*q+1 := by dsimp [q]; omega
    have aj := ih q (by dsimp [q]; omega)
    rcases de with e|e
    · rw [e,double_weight,odd_weight]
      omega
    · rw [e,odd_weight,show 2*q+1+1=2*(q+1) by omega,double_weight,
        show 3*(2*q+1)=2*(3*q+1)+1 by omega,odd_weight,
        show 2*(3*q+1)+1+1=2*(3*q+2) by omega,double_weight,
        show 2*(3*q+1)+1+2=2*(3*q+2)+1 by omega,odd_weight]
      omega

/-- Binary digit sums cannot both collapse too far when one triples a number
and when one adds a single power of two to that number. -/
theorem triple_plus_bit (b e : ℕ) : s2 b ≤ s2 (b+2^e)+s2 (3*b) := by
  let m := (2:ℕ)^e
  let q := b/m
  let r := b%m
  let d := (3*r)/m
  let s := (3*r)%m
  have pm : 0 < m := by dsimp [m]; positivity
  have rlo : r < m := Nat.mod_lt _ pm
  have slo : s < m := Nat.mod_lt _ pm
  have eq : b=r+m*q := (Nat.mod_add_div b m).symm
  have second : 3*r=s+m*d := (Nat.mod_add_div (3*r) m).symm
  have db : d < 3 := (Nat.div_lt_iff_lt_mul pm).mpr (by omega)
  have raw := separated_weight (y:=q) (show r < 2^e from rlo)
  change s2 (r+m*q)=s2 r+s2 q at raw
  rw [←eq] at raw
  have xp := separated_weight (y:=q+1) (show r < 2^e from rlo)
  change s2 (r+m*(q+1))=s2 r+s2 (q+1) at xp
  rw [show r+m*(q+1)=b+2^e by rw [eq]; dsimp [m]; ring] at xp
  have X := separated_weight (y:=3*q+d) (show s < 2^e from slo)
  change s2 (s+m*(3*q+d))=s2 s+s2 (3*q+d) at X
  have rep : 3*b=s+m*(3*q+d) := by rw [eq]; nlinarith only [second]
  rw [←rep] at X
  have aux := triple_carries q
  interval_cases d <;> (try simp only [add_zero] at X) <;> omega

theorem triple_shift (b : ℕ) (u : ℤ) : s2 b ≤ shiftWeight 1 b u+s2 (3*b) := by
  by_cases pos : 0 ≤ u
  · have z : (-u).toNat=0 := by omega
    simp only [shiftWeight,z,pow_zero,one_mul,mul_one]
    rw [add_comm (2^u.toNat) b]
    exact triple_plus_bit b u.toNat
  · have z : u.toNat=0 := by omega
    have e : 1 ≤ (-u).toNat := by omega
    have cut : 1 < (2:ℕ)^(-u).toNat := Nat.one_lt_pow (by omega) (by decide)
    simp only [shiftWeight,z,pow_zero,mul_one,separated_weight cut]
    omega

/-- The normalized pattern (3,B,1,1) increases binary weight by at least two
for every choice of relative shifts and every positive B. -/
theorem triple_end_surplus {B : ℕ} (p : 0 < B) (u v z : ℤ) :
    s2 3+s2 B+1+1+2 ≤ outerWeight 3 B 1 1+mixedWeight 3 B 1 1 u v z := by
  simp only [outerWeight,mixedWeight,mul_one,one_mul,one_pow,
    show s2 1=1 by decide,show s2 (3^2)=2 by decide,show s2 3=2 by decide]
  have m : 0 < shiftWeight (B^2) 3 u := by unfold shiftWeight; apply weight_pos_of_pos; positivity
  have n : 0 < shiftWeight 3 B v := by unfold shiftWeight; apply weight_pos_of_pos; positivity
  have r := triple_shift B z
  omega

theorem three_leading_two_pure {B : ℕ} (ob : Odd B) (input : s2 3+s2 B+1+1=14)
    (ok : compatible 3 B 1 1) : False := by
  obtain ⟨u,v,z,_,e⟩ := ok
  have p : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have excess := triple_end_surplus p u v z
  omega

end A261593Fourteen
#print axioms A261593Fourteen.triple_shift
