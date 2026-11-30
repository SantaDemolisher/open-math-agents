import RunRow0
import RunRow1
import RunRow2
import RunRow3
import RunRow4
import RunRow5
import RunRow6
import RunRow7
import RunRow8
import RunRow9
import RunRow10
import RunRow11
import RunRow12
import RunRow13
import RunRow14
namespace TwoRuns
open OMA.S_oeis_a261593
set_option maxHeartbeats 2500000 in
/-- Complete classification, simultaneously for every pair of run lengths
and every positive number of zero bits between them. -/
theorem equal_iff {a b g : ℕ} (ha : 0<a) (hb : 0<b) (hg : 0<g) :
    s2 (number a b g ^2)=a+b ↔
    (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨
    (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b) := by
  have h0 (h : g+1≥a ∧ a+g≤b+1) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row0 ha hb hg h
    omega
  have h1 (h : b≥a ∧ g+1≥a ∧ a+g≥b+2 ∧ g≤b+1) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row1 ha hb hg h
    omega
  have h2 (h : b≥a ∧ g+1≥a ∧ g≥b+2 ∧ a+g≥b+2) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row2 ha hb hg h
    omega
  have h3 (h : a=2 ∧ b=1 ∧ g=1) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row3 ha hb hg h
    omega
  have h4 (h : b<a ∧ g+1≥a ∧ 2≤g ∧ g≤b+1) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row4 ha hb hg h
    omega
  have h5 (h : b<a ∧ g+1≥a ∧ g≥b+2) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row5 ha hb hg h
    omega
  have h6 (h : a+g≤b+1 ∧ g+2≤a) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row6 ha hb hg h
    omega
  have h7 (h : b≥a ∧ a+g≥b+2 ∧ g≤b+1 ∧ g+2≤a) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row7 ha hb hg h
    omega
  have h8 (h : g+b+1=a ∧ 2*b+2≥a) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row8 ha hb hg h
    omega
  have h9 (h : g+b+1=a ∧ 2*b+3≤a) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row9 ha hb hg h
    omega
  have h10 (h : b+1=a ∧ g=1 ∧ a≥3) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row10 ha hb hg h
    omega
  have h11 (h : b<a ∧ g+b≥a ∧ 2≤g ∧ g≤b+1 ∧ g+2≤a) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row11 ha hb hg h
    omega
  have h12 (h : b<a ∧ g+b≥a ∧ g≥b+2 ∧ g+2≤a) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row12 ha hb hg h
    omega
  have h13 (h : g≤b+1 ∧ g+b+2≤a) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row13 ha hb hg h
    omega
  have h14 (h : g≥b+2 ∧ g+b+2≤a) : (s2 (number a b g ^2)=a+b ↔ (b<g ∧ g+b<a) ∨ (2*g=a ∧ a≤b ∧ 2*b+4≤3*a) ∨ (2*g=b ∧ 4≤b ∧ b<a ∧ 2*a≤3*b)) := by
    have w := row14 ha hb hg h
    omega
  by_cases split0 : a≤g+1
  · by_cases split1 : a+g≤b+1
    · exact h0 (by omega)
    · by_cases split2 : a≤b
      · by_cases split3 : g≤b+1
        · exact h1 (by omega)
        · exact h2 (by omega)
      · by_cases split3 : g≤b+1
        · by_cases split4 : g=1
          · exact h3 (by omega)
          · exact h4 (by omega)
        · exact h5 (by omega)
  · by_cases split1 : a+g≤b+1
    · exact h6 (by omega)
    · by_cases split2 : a≤b
      · exact h7 (by omega)
      · by_cases split3 : g+b+1=a
        · by_cases split4 : 2*b+2≥a
          · exact h8 (by omega)
          · exact h9 (by omega)
        · by_cases split4 : a≤g+b
          · by_cases split5 : g=1
            · exact h10 (by omega)
            · by_cases split6 : g≤b+1
              · exact h11 (by omega)
              · exact h12 (by omega)
          · by_cases split5 : g≤b+1
            · exact h13 (by omega)
            · exact h14 (by omega)
end TwoRuns
#print axioms TwoRuns.equal_iff
