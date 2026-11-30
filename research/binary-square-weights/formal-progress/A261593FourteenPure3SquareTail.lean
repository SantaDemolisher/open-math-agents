import A261593FourteenPure3Base
import FactorPairsVerifier

namespace A261593ThreeFourteen
open OMA.S_oeis_a261593 A261593Weight FourteenTwoBlocks

/-- An odd factor of one of the two neighbors of b absorbs no power of 2. -/
theorem odd_square_factor_bound {b D k : ℕ} (ob : Odd b) (dpos : 0<D)
    (e : b^2=1+2^k*D) : b≤2*D+1 := by
  let t := b/4
  let q := 2*t+1
  have cases : b=4*t+1 ∨ b=4*t+3 := by have := Nat.odd_iff.mp ob; dsimp [t]; omega
  have oq : Odd q := ⟨t,rfl⟩
  have dv : q ∣ D*2^k := by
    rcases cases with E|E
    · refine ⟨8*t,?_⟩
      dsimp [q]; rw [E] at e; nlinarith only [e]
    · refine ⟨8*(t+1),?_⟩
      dsimp [q]; rw [E] at e; nlinarith only [e]
  have key := (oq.coprime_two_right.pow_right k).dvd_of_dvd_mul_right dv
  have bound := Nat.le_of_dvd dpos key
  dsimp [q] at bound
  omega

private def farOK (k d : ℕ) : Bool :=
  let n := 1+2^k*(2^d-9)
  let root := Nat.sqrt n
  decide (root^2≠n ∨ digitWeight root≠10)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
private theorem far0 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (0+k.val) (4+j.val)=true := by decide +kernel
private theorem far1 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (10+k.val) (4+j.val)=true := by decide +kernel
private theorem far2 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (20+k.val) (4+j.val)=true := by decide +kernel
private theorem far3 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (30+k.val) (4+j.val)=true := by decide +kernel
private theorem far4 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (40+k.val) (4+j.val)=true := by decide +kernel
private theorem far5 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (50+k.val) (4+j.val)=true := by decide +kernel
private theorem far6 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (60+k.val) (4+j.val)=true := by decide +kernel
private theorem far7 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (70+k.val) (4+j.val)=true := by decide +kernel
private theorem far8 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (80+k.val) (4+j.val)=true := by decide +kernel
private theorem far9 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (90+k.val) (4+j.val)=true := by decide +kernel
private theorem far10 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (100+k.val) (4+j.val)=true := by decide +kernel
private theorem far11 : ∀ k : Fin 10, ∀ j : Fin 52, farOK (110+k.val) (4+j.val)=true := by decide +kernel

theorem b_square_far {b k r : ℕ} (ob : Odd b) (wb : s2 b=10) (ek : 0<k)
    (E : b^2+9*2^k=1+2^r) : False := by
  have nb : 1<b := by by_contra! z; interval_cases b <;> norm_num [s2] at wb
  have ps := Nat.two_pow_pos k
  have mg : 8*2^k < 2^r := by nlinarith only [E,ps,nb]
  have rk : k+3<r := by
    by_contra! lower
    have le := Nat.pow_le_pow_right (by decide : 0<2) lower
    rw [pow_add] at le
    norm_num at le
    omega
  let d := r-k
  have de : k+d=r := by dsimp [d]; omega
  have d4 : 4≤d := by dsimp [d]; omega
  have pow16 := Nat.pow_le_pow_right (by decide : 0<2) d4
  norm_num at pow16
  let D := 2^d-9
  have pos : 0<D := by dsimp [D]; omega
  have ep : D+9=(2:ℕ)^d := by dsimp [D]; omega
  have fact : b^2=1+2^k*D := by
    rw [←de,pow_add,←ep] at E; nlinarith only [E]
  have sub : b^2-1=2^k*D := by omega
  have pre := weight_pred_of_odd (ob.pow : Odd (b^2))
  rw [sub,weight_shift] at pre
  have comp := complement_weight_equation (by decide : 0<9) ep
  have small := triangular_square_weight b
  rw [wb] at small
  have one : s2 (9-1)=1 := by decide
  have d55 : d≤55 := by omega
  have bnd := odd_square_factor_bound ob pos fact
  have big := Nat.pow_le_pow_right (by decide : 0<2) d55
  have bh : b < 2^57 := by dsimp [D] at bnd; norm_num at big ⊢; omega
  have kh : k<114 := by
    by_contra! high
    have blow := Nat.pow_le_pow_right (by decide : 0<2) high
    have H := Nat.mul_le_mul_left (2^k) (show 1≤D by omega)
    simp only [mul_one] at H
    have sq := Nat.mul_le_mul (show b≤2^57-1 by omega) (show b≤2^57-1 by omega)
    norm_num at blow sq
    nlinarith only [fact,H,sq,blow]
  have valid : farOK k d=true := by
    by_cases h0 : k < 10
    · have row := far0 ⟨k-0,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 0+(k-0)=k by omega,show 4+(d-4)=d by omega] using row
    by_cases h1 : k < 20
    · have row := far1 ⟨k-10,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 10+(k-10)=k by omega,show 4+(d-4)=d by omega] using row
    by_cases h2 : k < 30
    · have row := far2 ⟨k-20,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 20+(k-20)=k by omega,show 4+(d-4)=d by omega] using row
    by_cases h3 : k < 40
    · have row := far3 ⟨k-30,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 30+(k-30)=k by omega,show 4+(d-4)=d by omega] using row
    by_cases h4 : k < 50
    · have row := far4 ⟨k-40,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 40+(k-40)=k by omega,show 4+(d-4)=d by omega] using row
    by_cases h5 : k < 60
    · have row := far5 ⟨k-50,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 50+(k-50)=k by omega,show 4+(d-4)=d by omega] using row
    by_cases h6 : k < 70
    · have row := far6 ⟨k-60,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 60+(k-60)=k by omega,show 4+(d-4)=d by omega] using row
    by_cases h7 : k < 80
    · have row := far7 ⟨k-70,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 70+(k-70)=k by omega,show 4+(d-4)=d by omega] using row
    by_cases h8 : k < 90
    · have row := far8 ⟨k-80,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 80+(k-80)=k by omega,show 4+(d-4)=d by omega] using row
    by_cases h9 : k < 100
    · have row := far9 ⟨k-90,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 90+(k-90)=k by omega,show 4+(d-4)=d by omega] using row
    by_cases h10 : k < 110
    · have row := far10 ⟨k-100,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 100+(k-100)=k by omega,show 4+(d-4)=d by omega] using row
    by_cases h11 : k < 120
    · have row := far11 ⟨k-110,by omega⟩ ⟨d-4,by omega⟩
      simpa only [show 110+(k-110)=k by omega,show 4+(d-4)=d by omega] using row
    omega
  have f : 1+2^k*(2^d-9)=b^2 := fact.symm
  simp only [farOK,f,Nat.sqrt_eq',digitWeight_eq,ne_eq,not_true_eq_false,false_or,
    wb,decide_false,Bool.false_eq_true] at valid

end A261593ThreeFourteen
#print axioms A261593ThreeFourteen.b_square_far
