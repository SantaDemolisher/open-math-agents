import Mathlib
open scoped BigOperators
namespace OMA.S_mo_514729


noncomputable def mass (a : ℕ → ℕ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then p else if i = 1 then 1 - p else 0
  | n + 1, i =>
    let offset := a (n + 1) - a n
    p * (if i < a n then mass a p n i else 0) +
      (1 - p) * (if offset ≤ i ∧ i < a (n + 1) then mass a p n (i - offset) else 0)

noncomputable def entropy (a : ℕ → ℕ) (n : ℕ) (p : ℝ) : ℝ :=
  -(∑ i ∈ Finset.range (a n), mass a p n i * Real.log (mass a p n i))


end OMA.S_mo_514729

/-! The coefficient identity connecting the catalogue mass recursion in
MO 514729 to the finite weighted-subset-sum certificates. -/

namespace OMA.S_mo_514729

open Polynomial

noncomputable def bernoulliFactor (p : ℝ) (w : ℕ) : ℝ[X] :=
  C p + C (1-p) * X^w

noncomputable def lawPolynomial (a : ℕ → ℕ) (n : ℕ) (p : ℝ) : ℝ[X] :=
  bernoulliFactor p 1 * ∏ j ∈ Finset.range n, bernoulliFactor p (a (j+1)-a j)

theorem mass_outside {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 2)
    (n i : ℕ) (hi : a n ≤ i) (p : ℝ) : mass a p n i = 0 := by
  cases n with
  | zero =>
    have hi' : 2 ≤ i := h0 ▸ hi
    simp [mass,show i ≠ 0 by omega, show i ≠ 1 by omega]
  | succ n =>
    have hn : a n ≤ a (n+1) := ha (Nat.le_succ n)
    have h' : ¬ i < a n := by omega
    have h'' : ¬ i < a (n+1) := by exact Nat.not_lt_of_ge hi
    simp [mass, h', h'']

private theorem factor_coeff (P : ℝ[X]) (p : ℝ) (w i : ℕ) :
    (P*bernoulliFactor p w).coeff i =
      p*P.coeff i + (1-p)*(if w ≤ i then P.coeff (i-w) else 0) := by
  have he : P*bernoulliFactor p w = C p * P + C (1-p) * (P * X^w) := by
    unfold bernoulliFactor
    ring
  rw [he,coeff_add,coeff_C_mul,coeff_C_mul,coeff_mul_X_pow']

/-- Every bin in the source recurrence is the coefficient of the product
of its Bernoulli factors, including outside the support. A repeated support
length corresponds to multiplication by the constant factor one. -/
theorem mass_eq_coeff {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 2)
    (n i : ℕ) (p : ℝ) :
    mass a p n i = (lawPolynomial a n p).coeff i := by
  induction n generalizing i with
  | zero =>
    simp only [lawPolynomial,Finset.prod_range_zero, mul_one, bernoulliFactor, pow_one,
      coeff_add,coeff_C,coeff_C_mul_X,mass]
    by_cases h : i=0 <;> by_cases h' : i=1 <;> simp [h,h']
  | succ n ih =>
    have hP : lawPolynomial a (n+1) p =
        lawPolynomial a n p * bernoulliFactor p (a (n+1)-a n) := by
      simp [lawPolynomial,Finset.prod_range_succ,mul_assoc]
    rw [hP,factor_coeff, ← ih, ← ih]
    let d := a (n+1)-a n
    change p*(if i<a n then mass a p n i else 0) +
        (1-p)*(if d ≤ i ∧ i<a (n+1) then mass a p n (i-d) else 0) =
      p*mass a p n i + (1-p)*(if d ≤ i then mass a p n (i-d) else 0)
    have head : (if i<a n then mass a p n i else 0) = mass a p n i := by
      split
      · rfl
      · exact (mass_outside ha h0 _ _ (by omega) p).symm
    rw [head]
    by_cases h : i<a (n+1)
    · simp [h]
    · have hn : a n ≤ a (n+1) := ha (Nat.le_succ n)
      have htail : a n ≤ i-d := by dsimp [d]; omega
      simp [h, mass_outside ha h0 _ _ htail p]

end OMA.S_mo_514729


namespace HistogramTransport
open Finset

/-- Equal fibers, with arbitrary labels, preserve every additive statistic of the
nonzero masses, even when the two ambient ranges have different lengths. -/
theorem statistic {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (c d : Ω → ℕ) (A B : ℕ)
    (cA : ∀ x, c x < A) (dB : ∀ x, d x < B)
    (same : ∀ x y, c x=c y ↔ d x=d y) (f : ℝ → ℝ) (f0 : f 0=0) :
    (∑ i ∈ range A, f (∑ x, if c x=i then w x else 0)) =
     ∑ j ∈ range B, f (∑ x, if d x=j then w x else 0) := by
  classical
  let bins (e : Ω → ℕ) := univ.image e
  let mass (e : Ω → ℕ) (i : ℕ) := ∑ x, if e x=i then w x else 0
  have trim (e : Ω → ℕ) (M : ℕ) (bound : ∀ x, e x<M) :
      (∑ i ∈ bins e, f (mass e i)) = ∑ i ∈ range M, f (mass e i) := by
    apply sum_subset
    · intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (bound x)
    · intro i _ missing
      have h (x : Ω) : e x≠i := fun eq => missing (mem_image.mpr ⟨x,mem_univ _,eq⟩)
      simp [mass,h,f0]
  let translate (i : ℕ) := if h : ∃ x, c x=i then d h.choose else 0
  have tx (x : Ω) : translate (c x)=d x := by
    have hx : ∃ y, c y=c x := ⟨x,rfl⟩
    simpa only [translate,dif_pos hx] using (same hx.choose x).mp hx.choose_spec
  have image_eq : (bins c).image translate = bins d := by
    ext i
    simp only [bins,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨j,⟨x,rfl⟩,rfl⟩
      exact ⟨x,(tx x).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨c x,⟨x,rfl⟩,tx x⟩
  have inj : Set.InjOn translate (bins c : Set ℕ) := by
    intro i hi j hj eq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    exact (same x y).mpr (by simpa only [tx] using eq)
  change (∑ i ∈ range A, f (mass c i)) = ∑ j ∈ range B, f (mass d j)
  rw [←trim c A cA,←trim d B dB,←image_eq,Finset.sum_image inj]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  rw [tx]
  congr 1
  unfold mass
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : c y=c x
  · simp [h,(same y x).mp h]
  · have hd : d y≠d x := fun eq => h ((same y x).mpr eq)
    simp [h,hd]

end HistogramTransport
namespace EntropyAtomLaw
open OMA.S_mo_514729 Polynomial Finset

def step (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => a (i+1)-a i

def position (a : ℕ → ℕ) (s : Finset ℕ) := ∑ i ∈ s, step a i

def atom (n : ℕ) (p : ℝ) (s : Finset ℕ) := (1-p)^s.card*p^((n+1)-s.card)

theorem total (a : ℕ → ℕ) (ha : Monotone a) (h0 : a 0=2) (n : ℕ) :
    position a (range (n+1))+1=a n := by
  induction n with
  | zero => simp [position,step,h0]
  | succ n ih =>
    have add : position a (range (n+1+1))=position a (range (n+1))+(a (n+1)-a n) := by
      unfold position
      rw [sum_range_succ]
      rfl
    change position a (range (n+1+1))+1 = a (n+1)
    rw [add]
    have h : a n ≤ a (n+1) := ha (Nat.le_succ n)
    omega

theorem inside (a : ℕ → ℕ) (ha : Monotone a) (h0 : a 0=2) {n : ℕ} {s : Finset ℕ}
    (hs : s∈(range (n+1)).powerset) : position a s < a n := by
  have le : position a s ≤ position a (range (n+1)) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hs) (fun _ _ _ => Nat.zero_le _)
  have h := total a ha h0 n
  omega

private theorem product_mono (a : ℕ → ℕ) (s : Finset ℕ) (q : ℝ) :
    (∏ i ∈ s, C q * X^(step a i)) = C (q^s.card) * X^(position a s) := by
  simp [Finset.prod_mul_distrib, position, Finset.prod_pow_eq_pow_sum, map_pow]

theorem law_expansion (a : ℕ → ℕ) (n : ℕ) (p : ℝ) :
    lawPolynomial a n p = ∑ s ∈ (range (n+1)).powerset, C (atom n p s) * X^(position a s) := by
  have eq : lawPolynomial a n p = ∏ i ∈ range (n+1), bernoulliFactor p (step a i) := by
    rw [Finset.prod_range_succ']
    simp [lawPolynomial,step,mul_comm]
  rw [eq]
  simp only [bernoulliFactor,add_comm (C p)]
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro s hs
  rw [product_mono]
  have card := Finset.card_sdiff_of_subset (mem_powerset.mp hs)
  simp [atom,card, map_mul,map_pow,mul_comm,mul_assoc,mul_left_comm]

theorem mass_expansion (a : ℕ → ℕ) (ha : Monotone a) (h0 : a 0=2) (n i : ℕ) (p : ℝ) :
    mass a p n i = ∑ s ∈ (range (n+1)).powerset, if position a s=i then atom n p s else 0 := by
  rw [mass_eq_coeff ha h0,law_expansion,finsetSum_coeff]
  simp only [C_mul_X_pow_eq_monomial,coeff_monomial]

theorem transfer (a b : ℕ → ℕ) (ha : Monotone a) (hb : Monotone b) (a0 : a 0=2)
    (b0 : b 0=2) (n : ℕ) (same : ∀ s∈(range (n+1)).powerset, ∀ t∈(range (n+1)).powerset,
      position a s=position a t ↔ position b s=position b t)
    (p : ℝ) (f : ℝ → ℝ) (f0 : f 0=0) :
    (∑ i ∈ range (a n), f (mass a p n i)) = ∑ j ∈ range (b n), f (mass b p n j) := by
  classical
  let E := (range (n+1)).powerset
  have h := HistogramTransport.statistic (Ω:=↥E) (fun s => atom n p s.val)
    (fun s => position a s.val) (fun s => position b s.val) (a n) (b n)
    (fun s => inside a ha a0 s.property) (fun s => inside b hb b0 s.property)
    (fun s t => same s.val s.property t.val t.property) f f0
  have lift (e : ℕ → ℕ) (i : ℕ) :
      (∑ s : ↥E, if position e s.val=i then atom n p s.val else 0) =
      ∑ s ∈ E, if position e s=i then atom n p s else 0 :=
    Finset.sum_coe_sort E (fun s => if position e s=i then atom n p s else 0)
  simpa only [mass_expansion a ha a0,mass_expansion b hb b0,lift,E] using h

end EntropyAtomLaw

namespace EntropyCompression
open OMA.S_mo_514729 EntropyAtomLaw Finset

/-- At each stage one finite list of integer weight sequences represents every
attainable bin-mass list, simultaneously at every real bias. -/
theorem finite_representatives (n : ℕ) :
    ∃ B : ℕ, ∀ a : ℕ → ℕ, StrictMono a → a 0=2 →
    ∃ b : ℕ → ℕ, StrictMono b ∧ b 0=2 ∧ b n≤B ∧
      ∀ (p : ℝ) (f : ℝ → ℝ), f 0=0 →
        (∑ i ∈ range (a n), f (mass a p n i)) =
         ∑ j ∈ range (b n), f (mass b p n j) := by
  classical
  let E := (range (n+1)).powerset
  let code (a : ℕ → ℕ) (s t : ↥E) := decide (position a s.val=position a t.val)
  let pick (r : ↥E → ↥E → Bool) := if h : ∃ a : ℕ → ℕ, StrictMono a ∧ a 0=2 ∧ code a=r
    then h.choose else (fun i : ℕ => i+2)
  refine ⟨∑ r : (↥E → ↥E → Bool), pick r n,?_⟩
  intro a ha a0
  have existsA : ∃ b : ℕ → ℕ, StrictMono b ∧ b 0=2 ∧ code b=code a := ⟨a,ha,a0,rfl⟩
  have good : StrictMono (pick (code a)) ∧ pick (code a) 0=2 ∧ code (pick (code a))=code a := by
    simpa only [pick,dif_pos existsA] using existsA.choose_spec
  refine ⟨pick (code a),good.1,good.2.1,?_,?_⟩
  · exact single_le_sum (f:=fun r => pick r n) (fun _ _ => Nat.zero_le _) (mem_univ (code a))
  intro p f f0
  apply transfer a (pick (code a)) ha.monotone good.1.monotone a0 good.2.1 n _ p f f0
  intro s hs t ht
  have eq := congrFun (congrFun good.2.2 (⟨s,hs⟩ : ↥E)) (⟨t,ht⟩ : ↥E)
  change decide (position (pick (code a)) s=position (pick (code a)) t) =
      decide (position a s=position a t) at eq
  constructor
  · intro yes
    exact of_decide_eq_true (eq.trans (decide_eq_true yes))
  · intro yes
    exact of_decide_eq_true (eq.symm.trans (decide_eq_true yes))

end EntropyCompression

#print axioms EntropyCompression.finite_representatives
