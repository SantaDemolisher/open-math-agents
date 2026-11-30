import RunCarry
namespace TwoRuns
open OMA.S_oeis_a261593
theorem row11 {a b g : ℕ} (ha : 0<a) (hb : 0<b) (hg : 0<g)
    (h : b<a ∧ g+b≥a ∧ 2≤g ∧ g≤b+1 ∧ g+2≤a) : s2 (number a b g ^2)+(0)=(a+g+g) := by
  rcases h with ⟨h0,h1,h2,h3,h4⟩
  let xs : List (ℕ×ℤ) := [((a+1),(-1)),((a+g+1),1),((a+a),1),((a+b+g+1),(-1)),((a+a+g+1),(-1)),((a+a+g+g),1),((a+a+b+g+1),1),((a+a+b+g+g+1),(-1)),((a+a+b+b+g+g),1)]
  have cert : Good 1 (gaps 0 xs) (1+(((a+g+1)-(a+1))+(0+(1+(((a+a+g+1)-(a+b+g+1))+((((a+a+g+g)-(a+a+g+1))-1)+(0+(1+(((a+a+b+b+g+g)-(a+a+b+g+g+1))+0))))))))) := by
    change Good 1 [(((a+1)-0),(-1)),(((a+g+1)-(a+1)),1),(((a+a)-(a+g+1)),1),(((a+b+g+1)-(a+a)),(-1)),(((a+a+g+1)-(a+b+g+1)),(-1)),(((a+a+g+g)-(a+a+g+1)),1),(((a+a+b+g+1)-(a+a+g+g)),1),(((a+a+b+g+g+1)-(a+a+b+g+1)),(-1)),(((a+a+b+b+g+g)-(a+a+b+g+g+1)),1)] _
    apply one (by omega)
    apply minus_one
    apply zero
    apply one (by omega)
    apply minus_one
    apply minus_two (by omega)
    apply zero
    apply one (by omega)
    apply minus_one
    exact last_zero
  have sorted : ordered 0 xs := by
    simp only [xs,ordered]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩
  have expand : ((number a b g ^2 : ℕ):ℤ)=1+absolute xs := by
    push_cast
    rw [number_cast]
    simp only [xs,absolute,pow_add,pow_one]
    ring
  have hW := recover cert sorted expand
  omega
end TwoRuns
