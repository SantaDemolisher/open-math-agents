import A261593WeightBounds
import Mathlib

namespace FourteenTwoBlocks
open OMA.S_oeis_a261593 A261593Weight

def factorPairs : List ℕ → List (ℕ × ℕ)
  | [] => [(1,1)]
  | p::ps => ((factorPairs ps).map (fun z => (p*z.1,z.2))) ++
      ((factorPairs ps).map (fun z => (z.1,p*z.2)))

theorem includes_factors (ps : List ℕ) (hp : ∀ x∈ps, Nat.Prime x)
    {a b : ℕ} (hab : a*b=ps.prod) : (a,b)∈factorPairs ps := by
  induction ps generalizing a b with
  | nil =>
    have h : a*b=1 := hab
    have ha := Nat.eq_one_of_mul_eq_one_right h
    have hb := Nat.eq_one_of_mul_eq_one_left h
    subst a; subst b
    simp [factorPairs]
  | cons p ps ih =>
    have pp := hp p (List.mem_cons_self ..)
    have rest : ∀ x∈ps, Nat.Prime x := fun x h => hp x (List.mem_cons_of_mem p h)
    change a*b=p*ps.prod at hab
    have dvd : p∣a*b := ⟨ps.prod,hab⟩
    rcases pp.dvd_mul.mp dvd with ha|hb
    · obtain ⟨u,rfl⟩ := ha
      have h : u*b=ps.prod := Nat.eq_of_mul_eq_mul_left pp.pos (by simpa [Nat.mul_assoc] using hab)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(u,b),ih rest h,rfl⟩)
    · obtain ⟨v,rfl⟩ := hb
      have h : a*v=ps.prod := Nat.eq_of_mul_eq_mul_left pp.pos (by
        simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hab)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(a,v),ih rest h,rfl⟩)

def wtLoop : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => if n=0 then 0 else n%2+wtLoop k (n/2)

theorem wtLoop_eq (k n : ℕ) (h : n≤k) : wtLoop k n=s2 n := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n=0 := by omega
    rfl
  | succ k ih =>
    by_cases hn : n=0
    · subst n; rfl
    rw [wtLoop,if_neg hn,ih (n/2) (by omega)]
    exact (half_weight n).symm

def digitWeight (n : ℕ) := wtLoop n n

theorem digitWeight_eq (n : ℕ) : digitWeight n=s2 n := wtLoop_eq n n le_rfl

def checkFactors (ps : List ℕ) : Bool :=
  (factorPairs ps).all (fun (a,b) =>
    decide (digitWeight a+digitWeight b ≠ 14 ∨ digitWeight (a*a)+2+digitWeight (b*b) ≠ 14))

theorem checks_exclude {ps : List ℕ} (hp : ∀ q∈ps, Nat.Prime q) (hc : checkFactors ps=true)
    {a b : ℕ} (hab : a*b=ps.prod) (hi : s2 a+s2 b=14) :
    s2 (a^2)+2+s2 (b^2)≠14 := by
  have h := List.all_eq_true.mp hc (a,b) (includes_factors ps hp hab)
  simp only [decide_eq_true_eq,digitWeight_eq] at h
  simpa [pow_two] using h.resolve_left (by omega)

end FourteenTwoBlocks
#print axioms FourteenTwoBlocks.checks_exclude
