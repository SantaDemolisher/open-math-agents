import A261593ProductSeed
import A261593SparseSquareSeed

namespace A261593SparseSquare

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

theorem next_square_bit {n x p u : ℕ} (en : n=x+2^p*u) (pu : 0 < u)
    (pp : 2 ≤ p) (ox : Odd x) (px : 1 < x) (ws : s2 (n^2)=3) :
    ∃ j v, p ≤ j ∧ j < bitLen (x^2) ∧ n=(x+2^j)+2^(j+1)*v ∧
      s2 ((x+2^j)^2 % 2^(j+2)) ≤ 2 := by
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
  have low : s2 ((x+2^j)^2%2^(j+2)) ≤ 2 := by rw [←eql]; omega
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
  have huge : 1 < x^2 := by nlinarith
  omega

end A261593SparseSquare

#print axioms A261593SparseSquare.next_square_bit
