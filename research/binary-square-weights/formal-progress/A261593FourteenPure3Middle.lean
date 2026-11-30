import A261593FourteenPure3Base
import FactorPairsVerifier

namespace A261593ThreeFourteen
open OMA.S_oeis_a261593 A261593Weight A261593Fourteen FourteenTwoBlocks

private def middle_ok (b : ℕ) : Bool :=
  let wb := digitWeight b
  decide (b%2≠1 ∨ wb < 2 ∨ 6 < wb) ||
    let t := 12+digitWeight (b^2)-wb
    let c := 2^t-b^2
    decide (b^2+c≠2^t ∨ wb+digitWeight c≠13 ∨ digitWeight c≠digitWeight (b*c)+digitWeight (c^2)+1)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
private theorem row0 : ∀ j : Fin 1024, middle_ok (0+(j:ℕ))=true := by decide +kernel
private theorem row1 : ∀ j : Fin 1024, middle_ok (1024+(j:ℕ))=true := by decide +kernel
private theorem row2 : ∀ j : Fin 1024, middle_ok (2048+(j:ℕ))=true := by decide +kernel
private theorem row3 : ∀ j : Fin 1024, middle_ok (3072+(j:ℕ))=true := by decide +kernel
private theorem row4 : ∀ j : Fin 1024, middle_ok (4096+(j:ℕ))=true := by decide +kernel
private theorem row5 : ∀ j : Fin 1024, middle_ok (5120+(j:ℕ))=true := by decide +kernel
private theorem row6 : ∀ j : Fin 1024, middle_ok (6144+(j:ℕ))=true := by decide +kernel
private theorem row7 : ∀ j : Fin 1024, middle_ok (7168+(j:ℕ))=true := by decide +kernel
private theorem row8 : ∀ j : Fin 1024, middle_ok (8192+(j:ℕ))=true := by decide +kernel
private theorem row9 : ∀ j : Fin 1024, middle_ok (9216+(j:ℕ))=true := by decide +kernel
private theorem row10 : ∀ j : Fin 1024, middle_ok (10240+(j:ℕ))=true := by decide +kernel
private theorem row11 : ∀ j : Fin 1024, middle_ok (11264+(j:ℕ))=true := by decide +kernel
private theorem row12 : ∀ j : Fin 1024, middle_ok (12288+(j:ℕ))=true := by decide +kernel
private theorem row13 : ∀ j : Fin 1024, middle_ok (13312+(j:ℕ))=true := by decide +kernel
private theorem row14 : ∀ j : Fin 1024, middle_ok (14336+(j:ℕ))=true := by decide +kernel
private theorem row15 : ∀ j : Fin 1024, middle_ok (15360+(j:ℕ))=true := by decide +kernel

private theorem below {b : ℕ} (cap : b < 16384) : middle_ok b=true := by
  by_cases h0 : b < 1024
  · have z := row0 ⟨b-0,by omega⟩
    simpa only [show 0+(b-0)=b by omega] using z
  by_cases h1 : b < 2048
  · have z := row1 ⟨b-1024,by omega⟩
    simpa only [show 1024+(b-1024)=b by omega] using z
  by_cases h2 : b < 3072
  · have z := row2 ⟨b-2048,by omega⟩
    simpa only [show 2048+(b-2048)=b by omega] using z
  by_cases h3 : b < 4096
  · have z := row3 ⟨b-3072,by omega⟩
    simpa only [show 3072+(b-3072)=b by omega] using z
  by_cases h4 : b < 5120
  · have z := row4 ⟨b-4096,by omega⟩
    simpa only [show 4096+(b-4096)=b by omega] using z
  by_cases h5 : b < 6144
  · have z := row5 ⟨b-5120,by omega⟩
    simpa only [show 5120+(b-5120)=b by omega] using z
  by_cases h6 : b < 7168
  · have z := row6 ⟨b-6144,by omega⟩
    simpa only [show 6144+(b-6144)=b by omega] using z
  by_cases h7 : b < 8192
  · have z := row7 ⟨b-7168,by omega⟩
    simpa only [show 7168+(b-7168)=b by omega] using z
  by_cases h8 : b < 9216
  · have z := row8 ⟨b-8192,by omega⟩
    simpa only [show 8192+(b-8192)=b by omega] using z
  by_cases h9 : b < 10240
  · have z := row9 ⟨b-9216,by omega⟩
    simpa only [show 9216+(b-9216)=b by omega] using z
  by_cases h10 : b < 11264
  · have z := row10 ⟨b-10240,by omega⟩
    simpa only [show 10240+(b-10240)=b by omega] using z
  by_cases h11 : b < 12288
  · have z := row11 ⟨b-11264,by omega⟩
    simpa only [show 11264+(b-11264)=b by omega] using z
  by_cases h12 : b < 13312
  · have z := row12 ⟨b-12288,by omega⟩
    simpa only [show 12288+(b-12288)=b by omega] using z
  by_cases h13 : b < 14336
  · have z := row13 ⟨b-13312,by omega⟩
    simpa only [show 13312+(b-13312)=b by omega] using z
  by_cases h14 : b < 15360
  · have z := row14 ⟨b-14336,by omega⟩
    simpa only [show 14336+(b-14336)=b by omega] using z
  by_cases h15 : b < 16384
  · have z := row15 ⟨b-15360,by omega⟩
    simpa only [show 15360+(b-15360)=b by omega] using z
  omega

theorem pure_middle_heavy {b c : ℕ} {u : ℤ} (ob : Odd b) (oc : Odd c) (H : pureState b c u) :
    2 ≤ shiftWeight (b^2) c u := by
  obtain ⟨wb,wc,c11,sq4,pr2⟩ := pure_limits ob oc H
  obtain ⟨input,budget⟩ := H
  have pb : 0 < b := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < c := by have := Nat.odd_iff.mp oc; omega
  have pos : 0 < shiftWeight (b^2) c u := by unfold shiftWeight; apply weight_pos_of_pos; positivity
  by_contra! small
  have m : shiftWeight (b^2) c u=1 := by omega
  have simple := (shift_simple (ob.pow (n:=2)) oc u m).2
  obtain ⟨t,eq⟩ := (weight_one_iff _).mp simple
  have comp := complement_weight_equation (by positivity : 0 < b^2) (show c+b^2=2^t by omega)
  have pred := weight_pred_of_odd (ob.pow (n:=2))
  have wtri := triangular_square_weight b
  have tcap : t ≤ 27 := by
    have cut : s2 b ≤ 6 := by omega
    interval_cases e : s2 b <;> omega
  have p2 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) tcap
  have bcap : b < 16384 := by
    by_contra! big
    have square := Nat.mul_le_mul big big
    rw [←pow_two] at square
    norm_num at p2 square
    nlinarith
  have hit := below bcap
  unfold middle_ok at hit
  simp only [Bool.or_eq_true,decide_eq_true_eq,digitWeight_eq] at hit
  have odd := Nat.odd_iff.mp ob
  have et : 12+s2 (b^2)-s2 b=t := by omega
  rw [et,show 2^t-b^2=c by omega] at hit
  exact hit.elim (by omega) (by omega)

end A261593ThreeFourteen
#print axioms A261593ThreeFourteen.pure_middle_heavy
