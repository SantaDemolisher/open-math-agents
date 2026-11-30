import A261593SparseSquareStep

/-! Complete classification of odd three-bit squares whose roots have at most
eight binary ones. The finite search checks all nonbinomial root possibilities. -/

namespace A261593SparseSquare

open A261593Weight OMA.S_oeis_a261593

def terminal (x : ℕ) : Bool := decide (s2 x ≤ 2 ∨ s2 (x^2)≠3 ∨ x=7 ∨ x=23)

def search : ℕ → ℕ → ℕ → Bool
  | 0,_,x => terminal x
  | d+1,p,x => terminal x && (List.range (bitLen (x^2))).all fun j =>
      decide (j < p ∨ 2 < s2 ((x+2^j)^2%2^(j+2))) || search d (j+1) (x+2^j)

private theorem search_sound {n : ℕ} (sq : s2 (n^2)=3) (big : 2 < s2 n) {d p x u : ℕ}
    (H : search d p x=true) (en : n=x+2^p*u) (pp : 2 ≤ p) (ox : Odd x)
    (xp : 1 < x) (hx : x < 2^p) (budget : s2 n ≤ s2 x+d) : n=7 ∨ n=23 := by
  induction d generalizing p x u with
  | zero =>
    change terminal x=true at H
    rw [en,separated_weight hx] at budget
    have z := (weight_zero_iff u).mp (by omega)
    rw [z,mul_zero,add_zero] at en
    rw [en] at sq big ⊢
    simp only [terminal,decide_eq_true_eq] at H
    exact (H.resolve_left (by omega)).resolve_left (by omega)
  | succ d ih =>
    simp only [search,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,
      decide_eq_true_eq] at H
    obtain ⟨fin,tab⟩ := H
    by_cases zu : u=0
    · rw [zu,mul_zero,add_zero] at en
      rw [en] at sq big ⊢
      simp only [terminal,decide_eq_true_eq] at fin
      exact (fin.resolve_left (by omega)).resolve_left (by omega)
    obtain ⟨j,v,jp,lim,N,low⟩ := next_square_bit en (by omega) pp ox xp sq
    have check := (tab j lim).resolve_left (by omega)
    have sz := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) jp)
    have wk := separated_weight (y:=1) sz
    rw [mul_one,show s2 1=1 by decide] at wk
    have od : Odd (x+2^j) := by
      obtain ⟨b,eb⟩ := ox
      obtain ⟨t,et⟩ : ∃ t,j=t+1 := ⟨j-1,by omega⟩
      exact ⟨b+2^t,by rw [eb,et,pow_succ]; ring⟩
    exact ih check N (by omega) od (by omega) (by rw [pow_succ]; omega) (by omega)

def table : Bool := (List.range 8).all fun s => decide (s=0) || search 6 (s+1) (1+2^s)

private theorem table_verified : table=true := by decide +kernel

/-- The sparse-square ingredient needed by the two original finiteness cases. -/
theorem restricted_square_three (n : ℕ) (on : Odd n) (small : s2 n ≤ 8) (sq : s2 (n^2)=3) :
    n=7 ∨ n=23 ∨ ∃ h : ℕ, 2 ≤ h ∧ n=2^h+1 := by
  obtain ⟨u,eu⟩ := on
  have pu : u≠0 := by
    intro z
    rw [z,mul_zero,zero_add] at eu
    rw [eu] at sq
    contradiction
  obtain ⟨t,c,oc,ec⟩ := Nat.exists_eq_two_pow_mul_odd pu
  let s := t+1
  have p : 0 < s := by dsimp only [s]; omega
  have en : n=1+2^s*c := by rw [eu,ec]; dsimp only [s]; rw [pow_succ]; ring
  have pw : 1 < (2:ℕ)^s := Nat.one_lt_pow (by omega) (by decide)
  by_cases unit : c=1
  · rw [unit,mul_one] at en
    have s2' : 2 ≤ s := by
      by_contra! h
      rw [en,show s=1 by omega] at sq
      contradiction
    exact Or.inr (Or.inr ⟨s,s2',en.trans (add_comm _ _)⟩)
  have pc : 1 < c := by have := Nat.odd_iff.mp oc; omega
  have cap : s < 8 := by
    by_cases h : t=0
    · dsimp only [s]; omega
    have G := sparse_seed_bound (by omega : 0 < t) oc pc (by simpa only [en,s] using sq)
    change t+2 ≤ s2 (1+2^s*c) at G
    rw [←en] at G
    dsimp only [s]
    omega
  have wc : 2 ≤ s2 c := by
    have := (weight_zero_iff c).mp
    have := (odd_weight_one_iff oc).mp
    omega
  have w1 : s2 1=1 := by decide
  have big : 2 < s2 n := by rw [en,separated_weight pw,w1]; omega
  have base := table_verified
  simp only [table,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at base
  have ok := (base s cap).resolve_left (by omega)
  obtain ⟨v,ev⟩ := oc
  have N : n=(1+2^s)+2^(s+1)*v := by rw [en,ev,pow_succ]; ring
  have od : Odd (1+2^s) := by
    exact ⟨2^t,by dsimp only [s]; rw [pow_succ]; omega⟩
  have wb := separated_weight (y:=1) pw
  rw [mul_one,w1] at wb
  have fin := search_sound sq big ok N (by omega) od (by omega)
    (by rw [pow_succ (2:ℕ) s]; omega) (by omega)
  exact fin.elim Or.inl (fun h => Or.inr (Or.inl h))

end A261593SparseSquare

#print axioms A261593SparseSquare.restricted_square_three
