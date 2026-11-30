import A261593ProductSearch

/-! A finite prefix search certified to cover every extension to a two-bit product. -/

namespace A261593FourteenPair

open A261593Weight A261593Product OMA.S_oeis_a261593

def endpoint (ok : ℕ → ℕ → Bool) (k x y : ℕ) : Bool :=
  decide (s2 x+s2 y≠k ∨ s2 (x*y)≠2) || ok x y

def search (ok : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,k,_,x,y => endpoint ok k x y
  | d+1,k,p,x,y => endpoint ok k x y && (decide (k ≤ s2 x+s2 y) ||
      (List.range (bitLen (x*y))).all fun j =>
        decide (j < p) || choices.all fun ef =>
          let X := x+2^j*ef.1
          let Y := y+2^j*ef.2
          decide (X*Y % 2^(j+1)≠1) || search ok d k (j+1) X Y)

private theorem missing_bits {a b x y p U V k : ℕ} (ea : a=x+2^p*U)
    (eb : b=y+2^p*V) (wx : x < 2^p) (wy : y < 2^p) (ki : s2 a+s2 b=k) :
    (a=x ∧ b=y) ∨ (0 < U+V ∧ s2 x+s2 y < k) := by
  by_cases z : U+V=0
  · obtain rfl : U=0 := by omega
    obtain rfl : V=0 := by omega
    exact Or.inl ⟨by simpa using ea,by simpa using eb⟩
  have zu := (weight_zero_iff U).mp
  have zv := (weight_zero_iff V).mp
  rw [ea,eb,separated_weight wx,separated_weight wy] at ki
  exact Or.inr ⟨by omega,by omega⟩

private theorem next_weight {x j e : ℕ} (h : x < 2^j) (e1 : e ≤ 1) :
    s2 (x+2^j*e)=s2 x+e := by
  rw [separated_weight h]
  interval_cases e <;> rfl

private theorem next_size {x j e : ℕ} (h : x < 2^j) (e1 : e ≤ 1) :
    x+2^j*e < 2^(j+1) := by
  have E := Nat.mul_le_mul_left (2^j) e1
  rw [mul_one] at E
  rw [pow_succ]
  omega

theorem search_sound {ok : ℕ → ℕ → Bool} {a b k r : ℕ} (eq : a*b=1+2^r) (wp : s2 (a*b)=2)
    (wi : s2 a+s2 b=k) 
    {d p x y U V : ℕ} (H : search ok d k p x y=true)
    (px : 1 < x) (py : 1 < y) (wx : x < 2^p) (wy : y < 2^p)
    (ea : a=x+2^p*U) (eb : b=y+2^p*V)
    (budget : k ≤ s2 x+s2 y+d) : ok a b=true := by
  induction d generalizing p x y U V with
  | zero =>
    change endpoint ok k x y=true at H
    simp only [endpoint,Bool.or_eq_true,decide_eq_true_eq] at H
    rcases missing_bits ea eb wx wy wi with ⟨rfl,rfl⟩ | ⟨_,lt⟩
    · exact H.resolve_left (by omega)
    · omega
  | succ d ih =>
    simp only [search,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,
      decide_eq_true_eq] at H
    obtain ⟨en,fr⟩ := H
    simp only [endpoint,Bool.or_eq_true,decide_eq_true_eq] at en
    rcases missing_bits ea eb wx wy wi with ⟨rfl,rfl⟩ | ⟨more,lt⟩
    · exact en.resolve_left (by omega)
    obtain ⟨j,e,f,u,v,jp,lim,le,lf,pos,A,B,rem⟩ := next_bit eq px py ea eb more
    have mem : (e,f) ∈ choices := by
      interval_cases e <;> interval_cases f <;> simp_all [choices]
    have next := ((fr.resolve_left (by omega)) j lim).resolve_left (by omega)
    have H' := next (e,f) mem
    change (x+2^j*e)*(y+2^j*f)%2^(j+1)≠1 ∨ search ok d k (j+1) (x+2^j*e) (y+2^j*f)=true at H'
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) jp
    have X := lt_of_lt_of_le wx pow
    have Y := lt_of_lt_of_le wy pow
    apply ih (H'.resolve_left (by omega)) (by omega) (by omega) (next_size X le) (next_size Y lf) A B
    rw [next_weight X le,next_weight Y lf]
    omega

def productCertificate (ok : ℕ → ℕ → Bool) (k : ℕ) : Bool :=
  (List.range k).all fun s =>
    decide (s=0 ∨ k < s+3) || search ok (k-4) k (s+1) (1+2^s) (1+2^s)

theorem product_certificate_sound {ok : ℕ → ℕ → Bool} {a b k : ℕ} (H : productCertificate ok k=true)
    (oa : Odd a) (ob : Odd b) (na : 1 < a) (nb : 1 < b)
    (wi : s2 a+s2 b=k) (wp : s2 (a*b)=2) : ok a b=true := by
  obtain ⟨r,eq⟩ := odd_weight_two_form (oa.mul ob) wp
  obtain ⟨s,A,B,sp,sb,ea,eb⟩ := bounded_seed oa ob na nb eq
  simp only [productCertificate,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at H
  have F := (H s (by omega)).resolve_left (by omega)
  have pow : 1 < (2:ℕ)^s := Nat.one_lt_pow (by omega) (by decide)
  have bound : 1+2^s < 2^(s+1) := by rw [pow_succ]; omega
  have W : s2 (1+2^s)=2 := by
    simpa only [mul_one,show s2 1=1 by decide] using separated_weight (y:=1) pow
  exact search_sound eq wp wi F (by omega) (by omega) bound bound ea eb (by rw [W]; omega)


def rows : List (ℕ×ℕ) := [(3,3),(3,11),(3,43),(3,171),(3,683),(3,2731),(3,10923),(3,43691),(5,13),(5,205),(5,3277),(5,52429),(9,57),(9,3641),(13,5),(13,20165),(17,241),(17,61681),(33,993),(65,4033),(129,16257),(257,65281)]

def cover (a b : ℕ) : Bool := decide (4 < s2 (a^2)) || decide ((a,b)∈rows)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
private theorem all_small (k : Fin 12) : productCertificate cover k=true := by
  fin_cases k <;> decide +kernel

theorem pair_cover {a b : ℕ} (oa : Odd a) (ob : Odd b) (ha : 1 < a) (hb : 1 < b)
    (sum : s2 a+s2 b ≤ 11) (product : s2 (a*b)=2) (square : s2 (a^2) ≤ 4) : (a,b)∈rows := by
  have h := product_certificate_sound (all_small ⟨s2 a+s2 b,by omega⟩) oa ob ha hb rfl product
  change cover a b=true at h
  simpa [cover,show ¬4 < s2 (a^2) by omega] using h

end A261593FourteenPair
#print axioms A261593FourteenPair.pair_cover
