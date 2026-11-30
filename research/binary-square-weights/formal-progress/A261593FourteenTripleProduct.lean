import A261593FourteenQuotients
import A261593FourteenSparse
import A261593FourteenTrinomial

namespace A261593Fourteen
open A261593Carry OMA.S_oeis_a261593 A261593Weight A261593Residual A261593FourteenTrinomial

def threeRows : ℕ → List ℕ
  | 3 => [7, 23, 27, 87, 91, 107, 343, 347, 363, 427, 1367, 1371, 1387, 1451, 1707, 5463, 5467, 5483, 5547, 5803, 6827, 21847, 21851, 21867, 21931, 22187, 23211, 27307]
  | 5 => [5, 7, 29, 53, 77, 103, 109, 413, 461, 821, 845, 1229, 1639, 1645, 1741, 6557, 6605, 7373, 13109, 13133, 13517, 19661, 26215, 26221, 26317, 27853]
  | 7 => [1, 3, 5, 7, 19, 23, 37, 39, 55, 147, 151, 183, 293, 295, 311, 439, 1171, 1175, 1207, 1463, 2341, 2343, 2359, 2487, 3511, 9363, 9367, 9399, 9655, 18725, 18727, 18743, 18871, 74899, 74903, 74935, 149797, 149799, 149815, 599187, 599191, 1198373, 1198375, 4793491, 9586981]
  | 9 => [9, 29, 121, 457, 569, 1821, 1849, 7289, 7737, 29129, 29241, 36409]
  | 17 => [17, 121, 497, 3857, 4337, 30841, 30961]
  | 23 => [3, 7, 23, 359, 1447, 2855, 5699, 6055, 11399, 45591]
  | 33 => [33, 497, 2017, 31777, 33761]
  | 65 => [65, 2017, 8129, 258113, 266177]
  | 129 => [129, 8129, 32641, 2080897, 2113409]
  | 257 => [257, 32641]
  | 513 => [513]
  | _ => []

private theorem three_3 {b : ℕ} (ob : Odd b) (wb : s2 b ≤ 9) (prod : s2 (3*b)=3) : b∈threeRows 3 := by
  apply quotient_three (ok:=fun x => x∈threeRows 3) (U:=18) (V:=17) (inv:=174763)
    (by decide) ob (by decide) rfl prod
  · decide
  · decide
  · exact lt_of_le_of_lt wb (by decide : 9 < s2 (174763%2^18))
  · have all : ∀ u : Fin 18, 0 < (u:ℕ) → ¬3∣1+2^(u:ℕ) → 9 < s2 ((1+2^(u:ℕ))*174763%2^17) := by decide +kernel
    intro u hu nd
    exact lt_of_le_of_lt wb (all u hu nd)
  · have all : ∀ u : Fin 18, ∀ v : Fin 17, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
        let n:=1+2^(u:ℕ)+2^(v:ℕ)
        3∣n → s2 (n/3) ≤ 9 → n/3 ∈ threeRows 3 := by decide +kernel
    intro u v hu hv n div eq
    exact all u v hu hv div (le_trans (le_of_eq eq) wb)

private theorem three_5 {b : ℕ} (ob : Odd b) (wb : s2 b ≤ 9) (prod : s2 (5*b)=3) : b∈threeRows 5 := by
  apply quotient_three (ok:=fun x => x∈threeRows 5) (U:=19) (V:=18) (inv:=314573)
    (by decide) ob (by decide) rfl prod
  · decide
  · decide
  · exact lt_of_le_of_lt wb (by decide : 9 < s2 (314573%2^19))
  · have all : ∀ u : Fin 19, 0 < (u:ℕ) → ¬5∣1+2^(u:ℕ) → 9 < s2 ((1+2^(u:ℕ))*314573%2^18) := by decide +kernel
    intro u hu nd
    exact lt_of_le_of_lt wb (all u hu nd)
  · have all : ∀ u : Fin 19, ∀ v : Fin 18, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
        let n:=1+2^(u:ℕ)+2^(v:ℕ)
        5∣n → s2 (n/5) ≤ 9 → n/5 ∈ threeRows 5 := by decide +kernel
    intro u v hu hv n div eq
    exact all u v hu hv div (le_trans (le_of_eq eq) wb)

private theorem three_7 {b : ℕ} (ob : Odd b) (wb : s2 b ≤ 9) (prod : s2 (7*b)=3) : b∈threeRows 7 := by
  apply quotient_three (ok:=fun x => x∈threeRows 7) (U:=14) (V:=27) (inv:=115043767)
    (by decide) ob (by decide) rfl prod
  · decide
  · decide
  · exact lt_of_le_of_lt wb (by decide : 9 < s2 (115043767%2^14))
  · have all : ∀ u : Fin 14, 0 < (u:ℕ) → ¬7∣1+2^(u:ℕ) → 9 < s2 ((1+2^(u:ℕ))*115043767%2^27) := by decide +kernel
    intro u hu nd
    exact lt_of_le_of_lt wb (all u hu nd)
  · have all : ∀ u : Fin 14, ∀ v : Fin 27, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
        let n:=1+2^(u:ℕ)+2^(v:ℕ)
        7∣n → s2 (n/7) ≤ 9 → n/7 ∈ threeRows 7 := by decide +kernel
    intro u v hu hv n div eq
    exact all u v hu hv div (le_trans (le_of_eq eq) wb)

private theorem three_9 {b : ℕ} (ob : Odd b) (wb : s2 b ≤ 9) (prod : s2 (9*b)=3) : b∈threeRows 9 := by
  apply quotient_three (ok:=fun x => x∈threeRows 9) (U:=18) (V:=20) (inv:=233017)
    (by decide) ob (by decide) rfl prod
  · decide
  · decide
  · exact lt_of_le_of_lt wb (by decide : 9 < s2 (233017%2^18))
  · have all : ∀ u : Fin 18, 0 < (u:ℕ) → ¬9∣1+2^(u:ℕ) → 9 < s2 ((1+2^(u:ℕ))*233017%2^20) := by decide +kernel
    intro u hu nd
    exact lt_of_le_of_lt wb (all u hu nd)
  · have all : ∀ u : Fin 18, ∀ v : Fin 20, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
        let n:=1+2^(u:ℕ)+2^(v:ℕ)
        9∣n → s2 (n/9) ≤ 9 → n/9 ∈ threeRows 9 := by decide +kernel
    intro u v hu hv n div eq
    exact all u v hu hv div (le_trans (le_of_eq eq) wb)

private theorem three_17 {b : ℕ} (ob : Odd b) (wb : s2 b ≤ 9) (prod : s2 (17*b)=3) : b∈threeRows 17 := by
  apply quotient_three (ok:=fun x => x∈threeRows 17) (U:=21) (V:=20) (inv:=1110257)
    (by decide) ob (by decide) rfl prod
  · decide
  · decide
  · exact lt_of_le_of_lt wb (by decide : 9 < s2 (1110257%2^21))
  · have all : ∀ u : Fin 21, 0 < (u:ℕ) → ¬17∣1+2^(u:ℕ) → 9 < s2 ((1+2^(u:ℕ))*1110257%2^20) := by decide +kernel
    intro u hu nd
    exact lt_of_le_of_lt wb (all u hu nd)
  · have all : ∀ u : Fin 21, ∀ v : Fin 20, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
        let n:=1+2^(u:ℕ)+2^(v:ℕ)
        17∣n → s2 (n/17) ≤ 9 → n/17 ∈ threeRows 17 := by decide +kernel
    intro u v hu hv n div eq
    exact all u v hu hv div (le_trans (le_of_eq eq) wb)

private theorem three_23 {b : ℕ} (ob : Odd b) (wb : s2 b ≤ 9) (prod : s2 (23*b)=3) : b∈threeRows 23 := by
  apply quotient_three (ok:=fun x => x∈threeRows 23) (U:=14) (V:=24) (inv:=12400551)
    (by decide) ob (by decide) rfl prod
  · decide
  · decide
  · exact lt_of_le_of_lt wb (by decide : 9 < s2 (12400551%2^14))
  · have all : ∀ u : Fin 14, 0 < (u:ℕ) → ¬23∣1+2^(u:ℕ) → 9 < s2 ((1+2^(u:ℕ))*12400551%2^24) := by decide +kernel
    intro u hu nd
    exact lt_of_le_of_lt wb (all u hu nd)
  · have all : ∀ u : Fin 14, ∀ v : Fin 24, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
        let n:=1+2^(u:ℕ)+2^(v:ℕ)
        23∣n → s2 (n/23) ≤ 9 → n/23 ∈ threeRows 23 := by decide +kernel
    intro u v hu hv n div eq
    exact all u v hu hv div (le_trans (le_of_eq eq) wb)

private theorem three_33 {b : ℕ} (ob : Odd b) (wb : s2 b ≤ 9) (prod : s2 (33*b)=3) : b∈threeRows 33 := by
  apply quotient_three (ok:=fun x => x∈threeRows 33) (U:=19) (V:=23) (inv:=1016801)
    (by decide) ob (by decide) rfl prod
  · decide
  · decide
  · exact lt_of_le_of_lt wb (by decide : 9 < s2 (1016801%2^19))
  · have all : ∀ u : Fin 19, 0 < (u:ℕ) → ¬33∣1+2^(u:ℕ) → 9 < s2 ((1+2^(u:ℕ))*1016801%2^23) := by decide +kernel
    intro u hu nd
    exact lt_of_le_of_lt wb (all u hu nd)
  · have all : ∀ u : Fin 19, ∀ v : Fin 23, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
        let n:=1+2^(u:ℕ)+2^(v:ℕ)
        33∣n → s2 (n/33) ≤ 9 → n/33 ∈ threeRows 33 := by decide +kernel
    intro u v hu hv n div eq
    exact all u v hu hv div (le_trans (le_of_eq eq) wb)

private theorem three_65 {b : ℕ} (ob : Odd b) (wb : s2 b ≤ 9) (prod : s2 (65*b)=3) : b∈threeRows 65 := by
  apply quotient_three (ok:=fun x => x∈threeRows 65) (U:=21) (V:=26) (inv:=16519105)
    (by decide) ob (by decide) rfl prod
  · decide
  · decide
  · exact lt_of_le_of_lt wb (by decide : 9 < s2 (16519105%2^21))
  · have all : ∀ u : Fin 21, 0 < (u:ℕ) → ¬65∣1+2^(u:ℕ) → 9 < s2 ((1+2^(u:ℕ))*16519105%2^26) := by decide +kernel
    intro u hu nd
    exact lt_of_le_of_lt wb (all u hu nd)
  · have all : ∀ u : Fin 21, ∀ v : Fin 26, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
        let n:=1+2^(u:ℕ)+2^(v:ℕ)
        65∣n → s2 (n/65) ≤ 9 → n/65 ∈ threeRows 65 := by decide +kernel
    intro u v hu hv n div eq
    exact all u v hu hv div (le_trans (le_of_eq eq) wb)

private theorem three_129 {b : ℕ} (ob : Odd b) (wb : s2 b ≤ 9) (prod : s2 (129*b)=3) : b∈threeRows 129 := by
  apply quotient_three (ok:=fun x => x∈threeRows 129) (U:=23) (V:=29) (inv:=266354561)
    (by decide) ob (by decide) rfl prod
  · decide
  · decide
  · exact lt_of_le_of_lt wb (by decide : 9 < s2 (266354561%2^23))
  · have all : ∀ u : Fin 23, 0 < (u:ℕ) → ¬129∣1+2^(u:ℕ) → 9 < s2 ((1+2^(u:ℕ))*266354561%2^29) := by decide +kernel
    intro u hu nd
    exact lt_of_le_of_lt wb (all u hu nd)
  · have all : ∀ u : Fin 23, ∀ v : Fin 29, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
        let n:=1+2^(u:ℕ)+2^(v:ℕ)
        129∣n → s2 (n/129) ≤ 9 → n/129 ∈ threeRows 129 := by decide +kernel
    intro u v hu hv n div eq
    exact all u v hu hv div (le_trans (le_of_eq eq) wb)

private theorem three_257 {b : ℕ} (ob : Odd b) (wb : s2 b ≤ 9) (prod : s2 (257*b)=3) : b∈threeRows 257 := by
  apply quotient_three (ok:=fun x => x∈threeRows 257) (U:=25) (V:=24) (inv:=16842497)
    (by decide) ob (by decide) rfl prod
  · decide
  · decide
  · exact lt_of_le_of_lt wb (by decide : 9 < s2 (16842497%2^25))
  · have all : ∀ u : Fin 25, 0 < (u:ℕ) → ¬257∣1+2^(u:ℕ) → 9 < s2 ((1+2^(u:ℕ))*16842497%2^24) := by decide +kernel
    intro u hu nd
    exact lt_of_le_of_lt wb (all u hu nd)
  · have all : ∀ u : Fin 25, ∀ v : Fin 24, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
        let n:=1+2^(u:ℕ)+2^(v:ℕ)
        257∣n → s2 (n/257) ≤ 9 → n/257 ∈ threeRows 257 := by decide +kernel
    intro u v hu hv n div eq
    exact all u v hu hv div (le_trans (le_of_eq eq) wb)

private theorem three_513 {b : ℕ} (ob : Odd b) (wb : s2 b ≤ 9) (prod : s2 (513*b)=3) : b∈threeRows 513 := by
  apply quotient_three (ok:=fun x => x∈threeRows 513) (U:=18) (V:=26) (inv:=261633)
    (by decide) ob (by decide) rfl prod
  · decide
  · decide
  · exact lt_of_le_of_lt wb (by decide : 9 < s2 (261633%2^18))
  · have all : ∀ u : Fin 18, 0 < (u:ℕ) → ¬513∣1+2^(u:ℕ) → 9 < s2 ((1+2^(u:ℕ))*261633%2^26) := by decide +kernel
    intro u hu nd
    exact lt_of_le_of_lt wb (all u hu nd)
  · have all : ∀ u : Fin 18, ∀ v : Fin 26, 0 < (u:ℕ) → (u:ℕ) < (v:ℕ) →
        let n:=1+2^(u:ℕ)+2^(v:ℕ)
        513∣n → s2 (n/513) ≤ 9 → n/513 ∈ threeRows 513 := by decide +kernel
    intro u v hu hv n div eq
    exact all u v hu hv div (le_trans (le_of_eq eq) wb)

private theorem binom_same {h j : ℕ} (hh : 0 < h) (hj : 0 < j)
    (prod : s2 ((2^h+1)*(1+2^j))=3) : h=j := by
  by_contra ne
  have ex := weight_of_distinct_powers [0,h,j,h+j] (by simp [List.nodup_cons]; omega)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,pow_zero,
    List.length_cons,List.length_nil] at ex
  have e : (2^h+1)*(1+2^j)=1+(2^h+(2^j+2^(h+j))) := by rw [pow_add]; ring
  rw [e] at prod
  omega

theorem triple_product_cover {a b : ℕ} (oa : Odd a) (ob : Odd b) (wa : 1 < s2 a)
    (sum : s2 a+s2 b ≤ 11) (prod : s2 (a*b)=3) (sq : s2 (a^2) ≤ 3) :
    b∈threeRows a ∨ (a=b ∧ s2 a=2) := by
  have pa : 0 < a := by have := Nat.odd_iff.mp oa; omega
  have pb : 0 < b := by have := Nat.odd_iff.mp ob; omega
  have wb := weight_pos_of_pos pb
  have aa := weight_product_ge_two wa pa
  rw [←pow_two] at aa
  rcases (show s2 (a^2)=2 ∨ s2 (a^2)=3 by omega) with E|E
  · obtain rfl := (odd_square_weight_two_iff oa).mp E
    exact Or.inl (three_3 ob (by omega) prod)
  · rcases A261593FourteenSparse.eleven_square_three oa (by omega) E with rfl|rfl|⟨h,hh,rfl⟩
    · exact Or.inl (three_7 ob (by omega) prod)
    · exact Or.inl (three_23 ob (by omega) prod)
    · have cut : 1 < (2:ℕ)^h := Nat.one_lt_pow (by omega) (by decide)
      have weight := separated_weight (y:=1) cut
      rw [mul_one,show s2 1=1 by decide,add_comm 1 (2^h)] at weight
      rcases (show s2 b=1 ∨ s2 b=2 ∨ 2 < s2 b by omega) with one|two|many
      · obtain rfl := (odd_weight_one_iff ob).mp one
        rw [mul_one] at prod
        omega
      · obtain ⟨j,eq⟩ := odd_weight_two_form ob two
        have jp : 0 < j := by
          by_contra! small
          rw [show j=0 by omega] at eq
          norm_num at eq
          rw [eq] at ob
          contradiction
        have same := binom_same (by omega : 0 < h) jp (by simpa only [eq] using prod)
        exact Or.inr ⟨by rw [eq,same,add_comm],by omega⟩
      · obtain ⟨u,v,hu,hv,eq⟩ := odd_weight_three_form (oa.mul ob) prod
        have limit := binomial_exponent_bounded hh hu hv eq many
        have h8 : h ≤ 8 := by omega
        left
        interval_cases h <;> first | exact three_5 ob (by omega) prod | exact three_9 ob (by omega) prod |
          exact three_17 ob (by omega) prod | exact three_33 ob (by omega) prod |
          exact three_65 ob (by omega) prod | exact three_129 ob (by omega) prod |
          exact three_257 ob (by omega) prod

end A261593Fourteen
#print axioms A261593Fourteen.triple_product_cover
