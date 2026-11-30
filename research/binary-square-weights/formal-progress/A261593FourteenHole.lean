import A261593FourteenSparse
import A261593FourBlocks
import A261593FiveAPValuations

namespace A261593Fourteen
open OMA.S_oeis_a261593 A261593Weight

private theorem odd_split {a : ℕ} (oa : Odd a) : a=1 ∨ 1 < s2 a := by
  have positive := Nat.odd_iff.mp oa
  have pos := weight_pos_of_pos (show 0 < a by omega)
  have w := (odd_weight_one_iff oa).mp
  omega

private theorem small_square {a : ℕ} (oa : Odd a) (w : s2 a ≤ 11) (small : s2 (a^2) ≤ 3) :
    s2 a ≤ 4 := by
  rcases odd_split oa with rfl|h
  · decide
  have positive := Nat.odd_iff.mp oa
  have ge := weight_product_ge_two h (show 0 < a by omega)
  rw [←pow_two] at ge
  rcases (show s2 (a^2)=2 ∨ s2 (a^2)=3 by omega) with E|E
  · obtain rfl := (odd_square_weight_two_iff oa).mp E
    decide
  · exact A261593FourteenSparse.root_weight_three oa w E

private theorem odd_square_residue {b : ℕ} (hb : Odd b) : ∃ j : ℕ, b^2=8*j+1 := by
  obtain ⟨i,hi⟩ := hb
  by_cases h : i%2=0
  · have E : i=2*(i/2) := by omega
    refine ⟨(i/2)*(2*(i/2)+1),?_⟩
    nlinarith only [congrArg (fun x : ℕ => x^2) hi,congrArg (fun x : ℕ => (2*x+1)^2) E]
  · have E : i=2*(i/2)+1 := by omega
    refine ⟨(i/2+1)*(2*(i/2)+1),?_⟩
    nlinarith only [congrArg (fun x : ℕ => x^2) hi,congrArg (fun x : ℕ => (2*x+1)^2) E]

private theorem pow_eight_or_small (e : ℕ) : 8∣2^e ∨ 2^e=1 ∨ 2^e=2 ∨ 2^e=4 := by
  by_cases h : 3 ≤ e
  · left
    obtain ⟨t,ht⟩ : ∃ t,e=3+t := ⟨e-3,by omega⟩
    exact ⟨2^t,by rw [ht,pow_add]; norm_num⟩
  · interval_cases e <;> decide


private theorem two_mod {x : ℕ} (ox : Odd x) (w : s2 x=2) :
    x ≤ 5 ∨ x%8=1 := by
  obtain ⟨t,et⟩ := odd_weight_two_form ox w
  rcases pow_eight_or_small t with ⟨k,ek⟩|ek|ek|ek <;> omega

private theorem contradict_residue {B C : ℕ} (ob : Odd B) (oc : Odd C)
    (hb : 1 < B) (hc : 1 < C) (wb : s2 B=2) (prod : s2 (B*C)=2)
    (mixed : s2 (B^2+C)=1) : False := by
  have bge : 3 ≤ B := by have := Nat.odd_iff.mp ob; omega
  have cge : 3 ≤ C := by have := Nat.odd_iff.mp oc; omega
  have low : 5 < B*C := by nlinarith
  have bc := (two_mod (ob.mul oc) prod).resolve_left (by omega)
  obtain ⟨n,en⟩ := odd_square_residue ob
  obtain ⟨t,et⟩ := (weight_one_iff (B^2+C)).mp mixed
  have large : 4 < B^2+C := by nlinarith
  have cc : C%8=7 := by
    rcases pow_eight_or_small t with ⟨k,ek⟩|ek|ek|ek <;> omega
  rw [Nat.mul_mod,cc] at bc
  rcases two_mod ob wb with h|h <;> omega

private theorem pure_a_only {B C D m n : ℕ} (ob : Odd B) (oc : Odd C) (od : Odd D)
    (hb : 1 < s2 B) (hc : 1 < s2 C) (hd : 1 < s2 D) (hm : 0 < m) (hn : 0 < n)
    (M : m=1 → s2 (B^2+C)=1) (N : n=1 → s2 (C^2+D)=1)
    (input : 1+s2 B+s2 C+s2 D=14)
    (output : 1+s2 B+m+s2 (B*C)+n+s2 (B*D)+s2 (C*D)+s2 (D^2)=14) : False := by
  have pb : 0 < B := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < C := by have := Nat.odd_iff.mp oc; omega
  have pd : 0 < D := by have := Nat.odd_iff.mp od; omega
  have bbig : 1 < B := by by_contra! h; interval_cases B <;> contradiction
  have cbig : 1 < C := by by_contra! h; interval_cases C <;> contradiction
  have BC := weight_product_ge_two hb pc
  have BD := weight_product_ge_two hb pd
  have CD := weight_product_ge_two hc pd
  have DD := weight_product_ge_two hd pd
  rw [←pow_two] at DD
  by_cases both : m=1 ∧ n=1
  · have sq : 3 ≤ s2 (D^2) := by
      by_contra! small
      obtain rfl := (odd_square_weight_two_iff od).mp (by omega)
      exact (by omega : C≠1) ((odd_square_plus_three oc).mp (N both.2))
    exact contradict_residue ob oc bbig cbig (by omega) (by omega) (M both.1)
  · obtain rfl := (odd_square_weight_two_iff od).mp (show s2 (D^2)=2 by omega)
    have w3 : s2 3=2 := by decide
    have Wb : s2 (3*B)=2 := by rw [mul_comm]; omega
    obtain ⟨j,eq,hj⟩ := odd_binomial_weight_two (h:=1) (by decide) ob Wb
    have ej : j=1 := by omega
    have eb : B=3 := by rw [eq,ej]; decide
    clear eq
    subst B
    have Wc : s2 (3*C)=2 := by omega
    obtain ⟨r,eq,hr⟩ := odd_binomial_weight_two (h:=1) (by decide) oc Wc
    have er : r=8 := by omega
    have ec : C=43691 := by rw [eq,er]; decide
    clear eq
    subst C
    have Mm : s2 (3^2+43691)≠1 := by decide
    have Nn : s2 (43691^2+3)≠1 := by decide
    omega

private theorem hole_core {a b c d m n : ℕ} (oa : Odd a) (ob : Odd b) (oc : Odd c) (od : Odd d)
    (hm : 0 < m) (hn : 0 < n) (M : m=1 → s2 (b^2+a*c)=1) (N : n=1 → s2 (c^2+a*d)=1)
    (input : s2 a+s2 b+s2 c+s2 d=14)
    (output : s2 (a^2)+s2 (a*b)+m+s2 (b*c)+n+s2 (b*d)+s2 (c*d)+s2 (d^2)=14) : False := by
  have w1 : s2 1=1 := by decide
  have pa : 0 < a := by have := Nat.odd_iff.mp oa; omega
  have wa := weight_pos_of_pos pa
  have pb : 0 < b := by have := Nat.odd_iff.mp ob; omega
  have wb := weight_pos_of_pos pb
  have pc : 0 < c := by have := Nat.odd_iff.mp oc; omega
  have wc := weight_pos_of_pos pc
  have pd : 0 < d := by have := Nat.odd_iff.mp od; omega
  have wd := weight_pos_of_pos pd
  rcases odd_split oa with rfl|ha
  · rcases odd_split ob with rfl|hb
    · rcases odd_split oc with rfl|hc
      · rcases odd_split od with rfl|hd
        · try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          omega
        · have Ldd := weight_product_ge_two hd pd
          rw [←pow_two] at Ldd
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          omega
      · rcases odd_split od with rfl|hd
        · try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          omega
        · have Lcd := weight_product_ge_two hc pd
          have Ldd := weight_product_ge_two hd pd
          rw [←pow_two] at Ldd
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          omega
    · rcases odd_split oc with rfl|hc
      · rcases odd_split od with rfl|hd
        · try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          omega
        · have Lbd := weight_product_ge_two hb pd
          have Ldd := weight_product_ge_two hd pd
          rw [←pow_two] at Ldd
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          omega
      · rcases odd_split od with rfl|hd
        · have Lbc := weight_product_ge_two hb pc
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          omega
        · have Lbc := weight_product_ge_two hb pc
          have Lbd := weight_product_ge_two hb pd
          have Lcd := weight_product_ge_two hc pd
          have Ldd := weight_product_ge_two hd pd
          rw [←pow_two] at Ldd
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          exact pure_a_only ob oc od hb hc hd hm hn M N input output
  · rcases odd_split ob with rfl|hb
    · rcases odd_split oc with rfl|hc
      · rcases odd_split od with rfl|hd
        · have Laa := weight_product_ge_two ha pa
          rw [←pow_two] at Laa
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          omega
        · have Laa := weight_product_ge_two ha pa
          rw [←pow_two] at Laa
          have Ldd := weight_product_ge_two hd pd
          rw [←pow_two] at Ldd
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          omega
      · rcases odd_split od with rfl|hd
        · have Laa := weight_product_ge_two ha pa
          rw [←pow_two] at Laa
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          omega
        · have Laa := weight_product_ge_two ha pa
          rw [←pow_two] at Laa
          have Lcd := weight_product_ge_two hc pd
          have Ldd := weight_product_ge_two hd pd
          rw [←pow_two] at Ldd
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          omega
    · rcases odd_split oc with rfl|hc
      · rcases odd_split od with rfl|hd
        · have Laa := weight_product_ge_two ha pa
          rw [←pow_two] at Laa
          have Lab := weight_product_ge_two ha pb
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          have Alow : 4 ≤ s2 (a^2) := by
            by_contra! h
            have small := small_square oa (by omega) (by omega)
            omega
          have bin : s2 b=2 := by omega
          have wt : s2 a=10 := by omega
          have pow := N (show n=1 by omega)
          rw [add_comm] at pow
          obtain ⟨t,eq,et⟩ := mersenne_from_weight pow
          have tt : t=10 := by omega
          have ee : a=1023 := by rw [eq,tt]; decide
          clear eq
          subst a
          have numeral : s2 (1023^2)=10 := by decide
          omega
        · have Laa := weight_product_ge_two ha pa
          rw [←pow_two] at Laa
          have Lab := weight_product_ge_two ha pb
          have Lbd := weight_product_ge_two hb pd
          have Ldd := weight_product_ge_two hd pd
          rw [←pow_two] at Ldd
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          obtain rfl := (odd_square_weight_two_iff oa).mp (show s2 (a^2)=2 by omega)
          obtain rfl := (odd_square_weight_two_iff od).mp (show s2 (d^2)=2 by omega)
          have w3 : s2 3=2 := by decide
          omega
      · rcases odd_split od with rfl|hd
        · have Laa := weight_product_ge_two ha pa
          rw [←pow_two] at Laa
          have Lab := weight_product_ge_two ha pb
          have Lbc := weight_product_ge_two hb pc
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          have small := small_square oa (by omega) (by omega)
          omega
        · have Laa := weight_product_ge_two ha pa
          rw [←pow_two] at Laa
          have Lab := weight_product_ge_two ha pb
          have Lbc := weight_product_ge_two hb pc
          have Lbd := weight_product_ge_two hb pd
          have Lcd := weight_product_ge_two hc pd
          have Ldd := weight_product_ge_two hd pd
          rw [←pow_two] at Ldd
          try simp only [one_pow,one_mul,mul_one,w1] at input output M N
          obtain rfl := (odd_square_weight_two_iff oa).mp (show s2 (a^2)=2 by omega)
          obtain rfl := (odd_square_weight_two_iff od).mp (show s2 (d^2)=2 by omega)
          have bad := odd_square_plus_nine oc
          apply bad
          exact N (by omega)

theorem hole_fourteen_impossible {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (input : s2 a+s2 b+s2 c+s2 d=14) (output : fourHoleWeight a b c d=14) : False := by
  obtain ⟨i,A,oa,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt ha)
  obtain ⟨j,B,ob,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hb)
  obtain ⟨k,C,oc,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hc)
  obtain ⟨l,D,od,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hd)
  simp only [weight_shift] at input
  unfold fourHoleWeight at output
  rw [square_weight_shift,product_weight_shift,product_weight_shift,product_weight_shift,
    product_weight_shift,square_weight_shift] at output
  exact hole_core (m:=s2 ((2^j*B)^2+2*(2^i*A)*(2^k*C)))
    (n:=s2 ((2^k*C)^2+2*(2^i*A)*(2^l*D))) oa ob oc od (weight_pos_of_pos (by positivity)) (weight_pos_of_pos (by positivity))
    (fun h => ((square_and_cross_simple oa ob oc).mp h).2)
    (fun h => ((square_and_cross_simple oa oc od).mp h).2) input output

end A261593Fourteen
#print axioms A261593Fourteen.hole_fourteen_impossible
