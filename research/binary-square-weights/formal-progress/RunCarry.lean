import MersenneProducts
namespace TwoRuns
open FourteenRuns A261593Weight OMA.S_oeis_a261593

def number (a b g : ℕ) := (2^a-1)+2^(a+g)*(2^b-1)

def eval (c : ℤ) : List (ℕ×ℤ) → ℤ
  | [] => c
  | (d,k)::xs => c + 2^d * eval k xs

theorem eval_add (c v : ℤ) (xs : List (ℕ×ℤ)) : eval (c+v) xs = eval c xs+v := by
  cases xs with
  | nil => rfl
  | cons pair xs => rcases pair with ⟨d,k⟩; simp only [eval]; ring

def Good (c : ℤ) (xs : List (ℕ×ℤ)) (w : ℕ) : Prop :=
  ∃ n : ℕ, (n:ℤ)=eval c xs ∧ s2 n=w

theorem last_zero : Good 0 [] 0 := ⟨0,rfl,rfl⟩

private theorem step {r d : ℕ} {c k t : ℤ} {xs : List (ℕ×ℤ)} {w : ℕ}
    (hr : r < 2^d) (hc : c=(r:ℤ)+2^d*t) (tail : Good (k+t) xs w) :
    Good c ((d,k)::xs) (s2 r+w) := by
  obtain ⟨n,hn,hw⟩ := tail
  refine ⟨r+2^d*n,?_,by rw [separated_weight hr,hw]⟩
  push_cast
  rw [hn,eval_add,eval,hc]
  ring

theorem zero {d k xs w} (ht : Good (k+0) xs w) : Good 0 ((d,k)::xs) (0+w) := by
  exact step (r:=0) (Nat.two_pow_pos d) (by ring) ht

theorem one {d k xs w} (hd : 0<d) (ht : Good (k+0) xs w) : Good 1 ((d,k)::xs) (1+w) := by
  exact step (r:=1) (Nat.one_lt_two_pow (by omega)) (by ring) ht

theorem zero_gap {d k c xs w} (hd : d=0) (ht : Good (k+c) xs w) : Good c ((d,k)::xs) (0+w) := by
  subst d
  exact step (r:=0) (by decide) (by ring) ht

theorem minus_one {d k xs w} (ht : Good (k+(-1)) xs w) : Good (-1) ((d,k)::xs) (d+w) := by
  have pos := Nat.two_pow_pos d
  have h : ((2^d-1:ℕ):ℤ)=(2:ℤ)^d-1 := by push_cast [Nat.cast_sub (by omega : 1≤2^d)]; rfl
  have raw : (-1:ℤ)=((2^d-1:ℕ):ℤ)+2^d*(-1) := by rw [h]; ring
  simpa only [mersenne_weight] using step (d:=d) (r:=2^d-1) (by omega) raw ht

theorem minus_two {d k xs w} (hd : 0<d) (ht : Good (k+(-1)) xs w) : Good (-2) ((d,k)::xs) ((d-1)+w) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  have pos := Nat.two_pow_pos j
  have power : 2*ones j+2=2^(j+1) := by unfold ones; rw [pow_succ]; omega
  have z : ((2*ones j:ℕ):ℤ)+2=(2:ℤ)^(j+1) := by exact_mod_cast power
  have raw : (-2:ℤ)=((2*ones j:ℕ):ℤ)+2^(j+1)*(-1) := by linarith
  simpa only [double_weight,weight_ones,Nat.succ_sub_one] using step (r:=2*ones j) (by omega) raw ht

def gaps (start : ℕ) : List (ℕ×ℤ) → List (ℕ×ℤ)
  | [] => []
  | (j,k)::xs => (j-start,k)::gaps j xs

def ordered (start : ℕ) : List (ℕ×ℤ) → Prop
  | [] => True
  | (j,_)::xs => start≤j ∧ ordered j xs

def absolute : List (ℕ×ℤ) → ℤ
  | [] => 0
  | (j,k)::xs => 2^j*k+absolute xs

theorem eval_eq (xs : List (ℕ×ℤ)) (start : ℕ) (c : ℤ) (h : ordered start xs) :
    2^start*eval c (gaps start xs) = 2^start*c + absolute xs := by
  induction xs generalizing start c with
  | nil => simp [gaps,eval,absolute]
  | cons pair xs ih =>
    rcases pair with ⟨j,k⟩
    obtain ⟨le,tail⟩ := h
    have p : (2:ℤ)^start*2^(j-start)=2^j := by rw [←pow_add]; congr 1; omega
    simp only [gaps,eval,absolute,mul_add,←mul_assoc,p,ih j k tail,add_assoc]

theorem recover {a b g w : ℕ} {xs : List (ℕ×ℤ)} (cert : Good 1 (gaps 0 xs) w)
    (sorted : ordered 0 xs) (expand : ((number a b g ^ 2 : ℕ):ℤ) = 1+absolute xs) :
    s2 (number a b g ^2)=w := by
  obtain ⟨n,hn,h⟩ := cert
  have e := eval_eq xs 0 1 sorted
  simp only [pow_zero,one_mul] at e
  have same : number a b g ^ 2=n := by exact_mod_cast expand.trans (e.symm.trans hn.symm)
  rwa [same]

theorem number_cast (a b g : ℕ) :
    (number a b g:ℤ)=2^(a+b+g)-2^(a+g)+2^a-1 := by
  have ap : 1≤2^a := Nat.two_pow_pos a
  have bp : 1≤2^b := Nat.two_pow_pos b
  unfold number
  push_cast [Nat.cast_sub ap,Nat.cast_sub bp]
  simp only [pow_add]
  ring

end TwoRuns
