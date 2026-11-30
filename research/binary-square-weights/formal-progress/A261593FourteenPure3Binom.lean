import A261593FourteenPure3Base
import A261593FourteenQuotients
import A261593FourteenTrinomial

namespace A261593ThreeFourteen
open OMA.S_oeis_a261593 A261593Weight A261593Fourteen A261593FourteenTrinomial A261593Residual

private theorem fix1 {c : ℕ} (oc : Odd c) (wc : s2 c=11) (pr : s2 (3*c)=3) :
    11 ≤ s2 (c^2)+3 := by
  apply quotient_three (U:=22) (V:=21) (inv:=2796203) (ok:=fun n => 11 ≤ s2 (n^2)+3)
    (by decide) oc (by decide) wc pr
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem fix2 {c : ℕ} (oc : Odd c) (wc : s2 c=11) (pr : s2 (5*c)=3) :
    11 ≤ s2 (c^2)+3 := by
  apply quotient_three (U:=23) (V:=22) (inv:=5033165) (ok:=fun n => 11 ≤ s2 (n^2)+3)
    (by decide) oc (by decide) wc pr
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem fix3 {c : ℕ} (oc : Odd c) (wc : s2 c=11) (pr : s2 (9*c)=3) :
    11 ≤ s2 (c^2)+3 := by
  apply quotient_three (U:=23) (V:=25) (inv:=14913081) (ok:=fun n => 11 ≤ s2 (n^2)+3)
    (by decide) oc (by decide) wc pr
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem fix4 {c : ℕ} (oc : Odd c) (wc : s2 c=11) (pr : s2 (17*c)=3) :
    11 ≤ s2 (c^2)+3 := by
  apply quotient_three (U:=23) (V:=26) (inv:=15790321) (ok:=fun n => 11 ≤ s2 (n^2)+3)
    (by decide) oc (by decide) wc pr
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem fix5 {c : ℕ} (oc : Odd c) (wc : s2 c=11) (pr : s2 (33*c)=3) :
    11 ≤ s2 (c^2)+3 := by
  apply quotient_three (U:=26) (V:=25) (inv:=34571233) (ok:=fun n => 11 ≤ s2 (n^2)+3)
    (by decide) oc (by decide) wc pr
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem fix6 {c : ℕ} (oc : Odd c) (wc : s2 c=11) (pr : s2 (65*c)=3) :
    11 ≤ s2 (c^2)+3 := by
  apply quotient_three (U:=23) (V:=28) (inv:=16519105) (ok:=fun n => 11 ≤ s2 (n^2)+3)
    (by decide) oc (by decide) wc pr
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem fix7 {c : ℕ} (oc : Odd c) (wc : s2 c=11) (pr : s2 (129*c)=3) :
    11 ≤ s2 (c^2)+3 := by
  apply quotient_three (U:=25) (V:=31) (inv:=266354561) (ok:=fun n => 11 ≤ s2 (n^2)+3)
    (by decide) oc (by decide) wc pr
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem fix8 {c : ℕ} (oc : Odd c) (wc : s2 c=11) (pr : s2 (257*c)=3) :
    11 ≤ s2 (c^2)+3 := by
  apply quotient_three (U:=27) (V:=34) (inv:=4278255361) (ok:=fun n => 11 ≤ s2 (n^2)+3)
    (by decide) oc (by decide) wc pr
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem fix9 {c : ℕ} (oc : Odd c) (wc : s2 c=11) (pr : s2 (513*c)=3) :
    11 ≤ s2 (c^2)+3 := by
  apply quotient_three (U:=29) (V:=37) (inv:=68585520641) (ok:=fun n => 11 ≤ s2 (n^2)+3)
    (by decide) oc (by decide) wc pr
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

private theorem fix10 {c : ℕ} (oc : Odd c) (wc : s2 c=11) (pr : s2 (1025*c)=3) :
    11 ≤ s2 (c^2)+3 := by
  apply quotient_three (U:=31) (V:=30) (inv:=1074789377) (ok:=fun n => 11 ≤ s2 (n^2)+3)
    (by decide) oc (by decide) wc pr
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem pure_binomial_product {b c : ℕ} {u : ℤ} (ob : Odd b) (oc : Odd c)
    (H : pureState b c u) (wb : s2 b=2) : s2 (b*c)≠3 := by
  obtain ⟨input,budget⟩ := H
  have wc : s2 c=11 := by omega
  intro pr
  have pb : 0 < b := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < c := by have := Nat.odd_iff.mp oc; omega
  have wm : 0 < shiftWeight (b^2) c u := by unfold shiftWeight; apply weight_pos_of_pos; positivity
  obtain ⟨h,eq⟩ := odd_weight_two_form ob wb
  have pos : 0 < h := by
    by_contra! z
    rw [show h=0 by omega] at eq
    norm_num at eq
    rw [eq] at ob
    contradiction
  obtain ⟨i,j,hi,hj,eq3⟩ := odd_weight_three_form (ob.mul oc) pr
  have upper : h ≤ 10 := by
    by_cases low : h=1
    · omega
    rw [eq,add_comm 1 (2^h)] at eq3
    have G := binomial_exponent_bounded (by omega : 2 ≤ h) hi hj eq3 (by omega : 2 < s2 c)
    omega
  have original := pr
  rw [eq] at pr
  have bound : 11 ≤ s2 (c^2)+3 := by
    interval_cases h <;> first
      | exact fix1 oc wc pr
      | exact fix2 oc wc pr
      | exact fix3 oc wc pr
      | exact fix4 oc wc pr
      | exact fix5 oc wc pr
      | exact fix6 oc wc pr
      | exact fix7 oc wc pr
      | exact fix8 oc wc pr
      | exact fix9 oc wc pr
      | exact fix10 oc wc pr
  omega

end A261593ThreeFourteen
#print axioms A261593ThreeFourteen.pure_binomial_product
