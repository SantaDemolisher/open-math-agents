import A261593FourteenAP
import A261593WeightBounds
import A261593BinomialResidual
import A261593ThreeAPHeavyEnds

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight A261593Residual

def modulus (k : ℕ) := 2^k-1

private theorem cycle_one (k : ℕ) : 2^k ≡ 1 [MOD modulus k] := by
  have pos : 0 < (2:ℕ)^k := by positivity
  have e : (2:ℕ)^k=1+modulus k := by unfold modulus; omega
  change (2^k)%(modulus k)=1%(modulus k)
  conv_lhs => rw [e]
  simp

theorem cycle_pow (k t : ℕ) : 2^t ≡ 2^(t%k) [MOD modulus k] := by
  have eq := Nat.mod_add_div t k
  have E : (2:ℕ)^t=2^(t%k)*(2^k)^(t/k) := by
    rw [←pow_mul,←pow_add,eq]
  rw [E]
  simpa using ((cycle_one k).pow (t/k)).mul_left ((2:ℕ)^(t%k))

/-- Folding the binary expansion modulo a Mersenne number cannot increase
the binary digit sum, including when carries cross the original boundary. -/
theorem cyclic_weight (k : ℕ) (hk : 0 < k) (n : ℕ) : s2 (n%modulus k) ≤ s2 n := by
  have pow : 1 < (2:ℕ)^k := Nat.one_lt_pow (by omega) (by decide)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < modulus k
    · rw [Nat.mod_eq_of_lt small]
    by_cases edge : n=modulus k
    · simp [edge,show s2 0=0 by decide]
    have big : 2^k ≤ n := by unfold modulus at edge small; omega
    let r := n%2^k
    let q := n/2^k
    have rq : n=r+2^k*q := (Nat.mod_add_div n (2^k)).symm
    have qr : 0 < q := Nat.div_pos big (by positivity)
    have dec : r+q < n := by nlinarith [Nat.mul_le_mul_right q (show 2 ≤ 2^k by omega)]
    have step := ih (r+q) dec
    have congr : n ≡ r+q [MOD modulus k] := by
      calc
        n ≡ r+2^k*q [MOD modulus k] := by rw [←rq]
        _ ≡ r+q [MOD modulus k] := by simpa using ((cycle_one k).mul_right q).add_left r
    have rr : r < 2^k := Nat.mod_lt _ (by positivity)
    have w := separated_weight (y:=q) rr
    rw [←rq] at w
    have add := weight_add_le r q
    change n%modulus k=(r+q)%modulus k at congr
    rw [congr]
    omega

/-- A relative shift can be cyclically normalized to keep the first term
stationary, using a common binary shift and a single residue index. -/
theorem cycle_relative (k : ℕ) (hk : 0 < k) (x y : ℕ) (z : ℤ) :
    ∃ r : Fin k, s2 ((x+2^(r:ℕ)*y)%modulus k) ≤ shiftWeight x y z := by
  let i := z.toNat
  let j := (-z).toNat
  let t := k-i%k
  let r := (j+t)%k
  refine ⟨⟨r,Nat.mod_lt _ hk⟩,?_⟩
  have cap : i%k < k := Nat.mod_lt _ hk
  have eq : i+t=k*(i/k+1) := by
    have := Nat.mod_add_div i k
    dsimp only [t]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have left : 2^(i+t) ≡ 1 [MOD modulus k] := by
    rw [eq,pow_mul]
    simpa using (cycle_one k).pow (i/k+1)
  have right := cycle_pow k (j+t)
  have c : 2^t*(2^i*x+2^j*y) ≡ x+2^r*y [MOD modulus k] := by
    rw [show 2^t*(2^i*x+2^j*y)=2^(i+t)*x+2^(j+t)*y by rw [pow_add,pow_add]; ring]
    simpa only [one_mul,r] using (left.mul_right x).add (right.mul_right y)
  have w := cyclic_weight k hk (2^t*(2^i*x+2^j*y))
  change (2^t*(2^i*x+2^j*y))%modulus k=(x+2^r*y)%modulus k at c
  rw [c,weight_shift] at w
  exact w

theorem cyclic_two {x a c k floor : ℕ} (hk : 0 < k) (oc : Odd c) (wc : s2 c=2)
    (tab : ∀ i j : Fin k, floor ≤ s2 ((x+a*(2^(i:ℕ)+2^(j:ℕ)))%modulus k)) (z : ℤ) :
    floor ≤ shiftWeight x (a*c) z := by
  obtain ⟨s,es⟩ := odd_weight_two_form oc wc
  obtain ⟨i,cap⟩ := cycle_relative k hk x (a*c) z
  let j : Fin k := ⟨((i:ℕ)+s)%k,Nat.mod_lt _ hk⟩
  have E : x+2^(i:ℕ)*(a*c)=x+a*(2^(i:ℕ)+2^((i:ℕ)+s)) := by rw [es,pow_add]; ring
  have modEq := (((cycle_pow k ((i:ℕ)+s)).add_left (2^(i:ℕ))).mul_left a).add_left x
  change (x+a*(2^(i:ℕ)+2^((i:ℕ)+s)))%modulus k=(x+a*(2^(i:ℕ)+2^(j:ℕ)))%modulus k at modEq
  rw [E,modEq] at cap
  exact le_trans (tab i j) cap

theorem cyclic_three {x a c k floor : ℕ} (hk : 0 < k) (oc : Odd c) (wc : s2 c=3)
    (tab : ∀ i j l : Fin k, floor ≤ s2 ((x+a*(2^(i:ℕ)+2^(j:ℕ)+2^(l:ℕ)))%modulus k)) (z : ℤ) :
    floor ≤ shiftWeight x (a*c) z := by
  obtain ⟨s,t,_,_,ec⟩ := odd_weight_three_form oc wc
  obtain ⟨i,cap⟩ := cycle_relative k hk x (a*c) z
  let j : Fin k := ⟨((i:ℕ)+s)%k,Nat.mod_lt _ hk⟩
  let l : Fin k := ⟨((i:ℕ)+t)%k,Nat.mod_lt _ hk⟩
  have E : x+2^(i:ℕ)*(a*c)=x+a*(2^(i:ℕ)+2^((i:ℕ)+s)+2^((i:ℕ)+t)) := by rw [ec,pow_add,pow_add]; ring
  have m := ((((cycle_pow k ((i:ℕ)+s)).add_left (2^(i:ℕ))).add (cycle_pow k ((i:ℕ)+t))).mul_left a).add_left x
  change (x+a*(2^(i:ℕ)+2^((i:ℕ)+s)+2^((i:ℕ)+t)))%modulus k =
    (x+a*(2^(i:ℕ)+2^(j:ℕ)+2^(l:ℕ)))%modulus k at m
  rw [E,m] at cap
  exact le_trans (tab i j l) cap

end A261593Fourteen
#print axioms A261593Fourteen.cyclic_three
