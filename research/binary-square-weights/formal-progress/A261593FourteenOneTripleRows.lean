import A261593FourteenQuotients
import A261593FourteenOneMod

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight


private def inputRows3 : List ℕ := [87383, 87387, 87403, 87467, 87723, 88747, 92843, 109227]

theorem one_fixed_three_3 {b : ℕ} (ob : Odd b) (wb : s2 b=10) (pr : s2 (3*b)=3) :
    ¬compatible 3 b 1 1 ∧ ¬compatible b 3 1 1 := by
  have hit : b∈inputRows3 := by
    apply quotient_three (ok:=fun x => x∈inputRows3) (U:=20) (V:=19) (inv:=699051)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows3.all fun x => closesOne 3 x && closesOne x 3)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 3 b && closesOne b 3)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows5 : List ℕ := [104861, 104909, 105677, 117965, 209717, 209741, 210125, 216269, 314573]

theorem one_fixed_three_5 {b : ℕ} (ob : Odd b) (wb : s2 b=10) (pr : s2 (5*b)=3) :
    ¬compatible 5 b 1 1 ∧ ¬compatible b 5 1 1 := by
  have hit : b∈inputRows5 := by
    apply quotient_three (ok:=fun x => x∈inputRows5) (U:=20) (V:=21) (inv:=838861)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows5.all fun x => closesOne 5 x && closesOne x 5)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 5 b && closesOne b 5)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows7 : List ℕ := [3511, 9655, 18871, 74935, 149815, 599191, 1198375, 4793491, 9586981]

theorem one_fixed_three_7 {b : ℕ} (ob : Odd b) (wb : s2 b=9) (pr : s2 (7*b)=3) :
    ¬compatible 7 b 1 1 ∧ ¬compatible b 7 1 1 := by
  have hit : b∈inputRows7 := by
    apply quotient_three (ok:=fun x => x∈inputRows7) (U:=14) (V:=27) (inv:=115043767)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows7.all fun x => closesOne 7 x && closesOne x 7)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 7 b && closesOne b 7)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows9 : List ℕ := [116509, 116537, 118329]

theorem one_fixed_three_9 {b : ℕ} (ob : Odd b) (wb : s2 b=10) (pr : s2 (9*b)=3) :
    ¬compatible 9 b 1 1 ∧ ¬compatible b 9 1 1 := by
  have hit : b∈inputRows9 := by
    apply quotient_three (ok:=fun x => x∈inputRows9) (U:=22) (V:=21) (inv:=2330169)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows9.all fun x => closesOne 9 x && closesOne x 9)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 9 b && closesOne b 9)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows15 : List ℕ := []

theorem one_fixed_three_15 {b : ℕ} (ob : Odd b) (wb : s2 b=8) (pr : s2 (15*b)=3) :
    ¬compatible 15 b 1 1 ∧ ¬compatible b 15 1 1 := by
  have hit : b∈inputRows15 := by
    apply quotient_three (ok:=fun x => x∈inputRows15) (U:=11) (V:=16) (inv:=61167)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows15.all fun x => closesOne 15 x && closesOne x 15)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 15 b && closesOne b 15)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows17 : List ℕ := [123377, 127217, 986897, 987377, 1110257]

theorem one_fixed_three_17 {b : ℕ} (ob : Odd b) (wb : s2 b=10) (pr : s2 (17*b)=3) :
    ¬compatible 17 b 1 1 ∧ ¬compatible b 17 1 1 := by
  have hit : b∈inputRows17 := by
    apply quotient_three (ok:=fun x => x∈inputRows17) (U:=22) (V:=25) (inv:=15790321)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows17.all fun x => closesOne 17 x && closesOne x 17)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 17 b && closesOne b 17)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows23 : List ℕ := [45591]

theorem one_fixed_three_23 {b : ℕ} (ob : Odd b) (wb : s2 b=8) (pr : s2 (23*b)=3) :
    ¬compatible 23 b 1 1 ∧ ¬compatible b 23 1 1 := by
  have hit : b∈inputRows23 := by
    apply quotient_three (ok:=fun x => x∈inputRows23) (U:=13) (V:=22) (inv:=4011943)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows23.all fun x => closesOne 23 x && closesOne x 23)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 23 b && closesOne b 23)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows31 : List ℕ := []

theorem one_fixed_three_31 {b : ℕ} (ob : Odd b) (wb : s2 b=7) (pr : s2 (31*b)=3) :
    ¬compatible 31 b 1 1 ∧ ¬compatible b 31 1 1 := by
  have hit : b∈inputRows31 := by
    apply quotient_three (ok:=fun x => x∈inputRows31) (U:=9) (V:=13) (inv:=7135)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows31.all fun x => closesOne 31 x && closesOne x 31)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 31 b && closesOne b 31)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows33 : List ℕ := []

theorem one_fixed_three_33 {b : ℕ} (ob : Odd b) (wb : s2 b=10) (pr : s2 (33*b)=3) :
    ¬compatible 33 b 1 1 ∧ ¬compatible b 33 1 1 := by
  have hit : b∈inputRows33 := by
    apply quotient_three (ok:=fun x => x∈inputRows33) (U:=20) (V:=24) (inv:=1016801)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows33.all fun x => closesOne 33 x && closesOne x 33)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 33 b && closesOne b 33)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows47 : List ℕ := [719]

theorem one_fixed_three_47 {b : ℕ} (ob : Odd b) (wb : s2 b=7) (pr : s2 (47*b)=3) :
    ¬compatible 47 b 1 1 ∧ ¬compatible b 47 1 1 := by
  have hit : b∈inputRows47 := by
    apply quotient_three (ok:=fun x => x∈inputRows47) (U:=11) (V:=21) (inv:=1918671)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows47.all fun x => closesOne 47 x && closesOne x 47)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 47 b && closesOne b 47)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows63 : List ℕ := []

theorem one_fixed_three_63 {b : ℕ} (ob : Odd b) (wb : s2 b=6) (pr : s2 (63*b)=3) :
    ¬compatible 63 b 1 1 ∧ ¬compatible b 63 1 1 := by
  have hit : b∈inputRows63 := by
    apply quotient_three (ok:=fun x => x∈inputRows63) (U:=8) (V:=10) (inv:=959)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows63.all fun x => closesOne 63 x && closesOne x 63)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 63 b && closesOne b 63)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows65 : List ℕ := []

theorem one_fixed_three_65 {b : ℕ} (ob : Odd b) (wb : s2 b=10) (pr : s2 (65*b)=3) :
    ¬compatible 65 b 1 1 ∧ ¬compatible b 65 1 1 := by
  have hit : b∈inputRows65 := by
    apply quotient_three (ok:=fun x => x∈inputRows65) (U:=22) (V:=27) (inv:=16519105)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows65.all fun x => closesOne 65 x && closesOne x 65)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 65 b && closesOne b 65)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows111 : List ℕ := [591]

theorem one_fixed_three_111 {b : ℕ} (ob : Odd b) (wb : s2 b=6) (pr : s2 (111*b)=3) :
    ¬compatible 111 b 1 1 ∧ ¬compatible b 111 1 1 := by
  have hit : b∈inputRows111 := by
    apply quotient_three (ok:=fun x => x∈inputRows111) (U:=11) (V:=17) (inv:=89743)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows111.all fun x => closesOne 111 x && closesOne x 111)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 111 b && closesOne b 111)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows127 : List ℕ := []

theorem one_fixed_three_127 {b : ℕ} (ob : Odd b) (wb : s2 b=5) (pr : s2 (127*b)=3) :
    ¬compatible 127 b 1 1 ∧ ¬compatible b 127 1 1 := by
  have hit : b∈inputRows127 := by
    apply quotient_three (ok:=fun x => x∈inputRows127) (U:=6) (V:=7) (inv:=127)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows127.all fun x => closesOne 127 x && closesOne x 127)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 127 b && closesOne b 127)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows129 : List ℕ := []

theorem one_fixed_three_129 {b : ℕ} (ob : Odd b) (wb : s2 b=10) (pr : s2 (129*b)=3) :
    ¬compatible 129 b 1 1 ∧ ¬compatible b 129 1 1 := by
  have hit : b∈inputRows129 := by
    apply quotient_three (ok:=fun x => x∈inputRows129) (U:=24) (V:=30) (inv:=266354561)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows129.all fun x => closesOne 129 x && closesOne x 129)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 129 b && closesOne b 129)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows255 : List ℕ := []

theorem one_fixed_three_255 {b : ℕ} (ob : Odd b) (wb : s2 b=4) (pr : s2 (255*b)=3) :
    ¬compatible 255 b 1 1 ∧ ¬compatible b 255 1 1 := by
  have hit : b∈inputRows255 := by
    apply quotient_three (ok:=fun x => x∈inputRows255) (U:=5) (V:=6) (inv:=63)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows255.all fun x => closesOne 255 x && closesOne x 255)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 255 b && closesOne b 255)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows257 : List ℕ := [130817, 16711937, 16842497]

theorem one_fixed_three_257 {b : ℕ} (ob : Odd b) (wb : s2 b=10) (pr : s2 (257*b)=3) :
    ¬compatible 257 b 1 1 ∧ ¬compatible b 257 1 1 := by
  have hit : b∈inputRows257 := by
    apply quotient_three (ok:=fun x => x∈inputRows257) (U:=26) (V:=33) (inv:=4278255361)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows257.all fun x => closesOne 257 x && closesOne x 257)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 257 b && closesOne b 257)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows511 : List ℕ := []

theorem one_fixed_three_511 {b : ℕ} (ob : Odd b) (wb : s2 b=3) (pr : s2 (511*b)=3) :
    ¬compatible 511 b 1 1 ∧ ¬compatible b 511 1 1 := by
  have hit : b∈inputRows511 := by
    apply quotient_three (ok:=fun x => x∈inputRows511) (U:=4) (V:=5) (inv:=31)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows511.all fun x => closesOne 511 x && closesOne x 511)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 511 b && closesOne b 511)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows513 : List ℕ := [130817]

theorem one_fixed_three_513 {b : ℕ} (ob : Odd b) (wb : s2 b=10) (pr : s2 (513*b)=3) :
    ¬compatible 513 b 1 1 ∧ ¬compatible b 513 1 1 := by
  have hit : b∈inputRows513 := by
    apply quotient_three (ok:=fun x => x∈inputRows513) (U:=28) (V:=27) (inv:=134479361)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows513.all fun x => closesOne 513 x && closesOne x 513)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 513 b && closesOne b 513)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

private def inputRows1023 : List ℕ := []

theorem one_fixed_three_1023 {b : ℕ} (ob : Odd b) (wb : s2 b=2) (pr : s2 (1023*b)=3) :
    ¬compatible 1023 b 1 1 ∧ ¬compatible b 1023 1 1 := by
  have hit : b∈inputRows1023 := by
    apply quotient_three (ok:=fun x => x∈inputRows1023) (U:=3) (V:=4) (inv:=15)
      (by decide) ob (by decide) wb pr
    · decide
    · decide
    · decide
    · decide +kernel
    · decide +kernel
  have all : (inputRows1023.all fun x => closesOne 1023 x && closesOne x 1023)=true := by decide +kernel
  have H := List.all_eq_true.mp all b hit
  change (closesOne 1023 b && closesOne b 1023)=true at H
  rw [Bool.and_eq_true] at H
  exact ⟨closesOne_sound (by decide) ob H.1,closesOne_sound ob (by decide) H.2⟩

end A261593Fourteen
