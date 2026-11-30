import A261593ProductSeed
import A261593SparseSquareSeed

namespace A261593FourteenSquare

open A261593Weight OMA.S_oeis_a261593

def bitLen (n : ℕ) : ℕ := (Nat.digits 2 n).length

private theorem square_extension (x j b : ℕ) :
    (x+2^(j+1)*b)^2 ≡ x^2 [MOD 2^(j+2)] := by
  have E : (x+2^(j+1)*b)^2=x^2+2^(j+2)*(x*b+2^j*b^2) := by
    rw [show j+2=(j+1)+1 by omega,pow_succ (2:ℕ) (j+1),pow_succ (2:ℕ) j]
    ring
  rw [E]
  simp [Nat.ModEq,Nat.add_mod]

private theorem fresh_bit {x j : ℕ} (ox : Odd x) (hj : 2 ≤ j) (hx : x^2 < 2^j) :
    (x+2^j)^2 % 2^(j+2) = x^2+2^(j+1) := by
  obtain ⟨b,eb⟩ := ox
  have q : (2:ℕ)^(j+2)*2^(j-2)=2^j*2^j := by
    rw [←pow_add,←pow_add,show (j+2)+(j-2)=j+j by omega]
  have E : (x+2^j)^2=x^2+2^(j+1)+2^(j+2)*(b+2^(j-2)) := by
    rw [mul_add,q,show j+2=(j+1)+1 by omega,pow_succ (2:ℕ) (j+1),pow_succ (2:ℕ) j,eb]
    ring
  rw [E,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  rw [show j+2=(j+1)+1 by omega,pow_succ (2:ℕ) (j+1),pow_succ (2:ℕ) j]
  omega

private theorem next_square_bit {n x p u : ℕ} (en : n=x+2^p*u) (pu : 0 < u)
    (pp : 2 ≤ p) (ox : Odd x) (px : 3 < x) (ws : s2 (n^2)=4) :
    ∃ j v, p ≤ j ∧ j < bitLen (x^2) ∧ n=(x+2^j)+2^(j+1)*v ∧
      s2 ((x+2^j)^2 % 2^(j+2)) ≤ 3 := by
  obtain ⟨t,b,ob,eb⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt pu)
  obtain ⟨v,ev⟩ := ob
  let j := p+t
  have pj : p ≤ j := by dsimp [j]; omega
  have hj : 2 ≤ j := by omega
  have N : n=(x+2^j)+2^(j+1)*v := by
    rw [en,eb,ev,pow_succ (2:ℕ) j]
    dsimp only [j]
    rw [pow_add]
    ring
  have xl : 2^j ≤ n := by omega
  have xx := Nat.mul_le_mul xl xl
  have jd : j+2 ≤ j+j := by omega
  have pw := Nat.pow_le_pow_right (by decide : 0 < 2) jd
  have E : 2^(j+2) ≤ n^2 := by rw [pow_add (2:ℕ) j j] at pw; simpa only [pow_two] using le_trans pw xx
  have qpos := Nat.div_pos E (by positivity : 0 < (2:ℕ)^(j+2))
  have wh := separated_weight (Nat.mod_lt (n^2) (by positivity : 0 < (2:ℕ)^(j+2))) (y:=n^2/2^(j+2))
  rw [Nat.mod_add_div,ws] at wh
  have wz := (weight_zero_iff (n^2/2^(j+2))).mp
  have eql := square_extension (x+2^j) j v
  rw [←N] at eql
  change n^2%2^(j+2)=(x+2^j)^2%2^(j+2) at eql
  have low : s2 ((x+2^j)^2%2^(j+2)) ≤ 3 := by rw [←eql]; omega
  refine ⟨j,v,pj,?_,N,low⟩
  by_contra! high
  have H : x^2 < 2^bitLen (x^2) := (Nat.digits_length_le_iff (by decide : 1<2) _).mp le_rfl
  have hx := lt_of_lt_of_le H (Nat.pow_le_pow_right (by decide : 0 < 2) high)
  rw [fresh_bit ox hj hx] at low
  have hv : x^2 < 2^(j+1) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  have nw := separated_weight (y:=1) hv
  rw [mul_one,show s2 1=1 by decide] at nw
  have odd_sq := (odd_weight_one_iff (ox.pow : Odd (x^2))).mp
  have zero_sq := (weight_zero_iff (x^2)).mp
  have sqtwo := (odd_square_weight_two_iff ox).mp
  have huge : 1 < x^2 := by nlinarith
  omega

def terminal (x : ℕ) : Bool := decide (s2 (x^2)≠4 ∨ x=15 ∨ x=47 ∨ x=111)

def search : ℕ → ℕ → ℕ → Bool
  | 0,_,x => terminal x
  | d+1,p,x => terminal x && (List.range (bitLen (x^2))).all fun j =>
      decide (j < p ∨ 3 < s2 ((x+2^j)^2%2^(j+2))) || search d (j+1) (x+2^j)

private theorem search_sound {n : ℕ} (sq : s2 (n^2)=4) {d p x u : ℕ}
    (H : search d p x=true) (en : n=x+2^p*u) (pp : 2 ≤ p) (ox : Odd x)
    (xp : 3 < x) (hx : x < 2^p) (budget : s2 n ≤ s2 x+d) : n=15 ∨ n=47 ∨ n=111 := by
  induction d generalizing p x u with
  | zero =>
    change terminal x=true at H
    rw [en,separated_weight hx] at budget
    have z := (weight_zero_iff u).mp (by omega)
    rw [z,mul_zero,add_zero] at en
    rw [en] at sq ⊢
    simp only [terminal,decide_eq_true_eq] at H
    exact H.resolve_left (by omega)
  | succ d ih =>
    simp only [search,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,
      decide_eq_true_eq] at H
    obtain ⟨fin,tab⟩ := H
    by_cases zu : u=0
    · rw [zu,mul_zero,add_zero] at en
      rw [en] at sq ⊢
      simp only [terminal,decide_eq_true_eq] at fin
      exact fin.resolve_left (by omega)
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


set_option maxRecDepth 6000 in
set_option maxHeartbeats 600000 in
private theorem table : search 7 3 7=true := by decide +kernel

/-- A classified subfamily of four-bit squares, independent of the published
tables. The possible odd roots congruent to seven modulo eight are explicit. -/
theorem seven_mod_eight {n : ℕ} (low : n%8=7) (w : s2 n≤10) (sq : s2 (n^2)=4) :
    n=15 ∨ n=47 ∨ n=111 := by
  have e : n=7+2^3*(n/8) := by have := Nat.mod_add_div n 8; omega
  apply search_sound sq table e (by decide) (by decide) (by decide) (by decide)
  have q : s2 7=3 := by decide
  omega

end A261593FourteenSquare
#print axioms A261593FourteenSquare.seven_mod_eight
