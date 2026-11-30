import Mathlib

namespace UnsignedTriangleCells
open Set
abbrev Plane := ℝ × ℝ
def cross (a b c : Plane) : ℝ := (b.1-a.1)*(c.2-a.2)-(c.1-a.1)*(b.2-a.2)
def same (U : Set Plane) (v : ℝ) (c d : Plane) := ∀ a∈U, ∀ b∈U,
  (cross a b c < v ↔ cross a b d < v)

def sameAbs (U : Set Plane) (v : ℝ) (c d : Plane) :=
  ∀ a∈U, ∀ b∈U, (|cross a b c| < v ↔ |cross a b d| < v)

theorem four_point (a b c d : Plane) :
    cross a b c - cross a b d + cross a c d - cross b c d = 0 := by
  dsimp [cross];ring

theorem unsigned_iff_signed {U : Set Plane} {v : ℝ} (hv : 0<v)
    (avoid : ∀ a∈U, ∀ b∈U, ∀ c∈U, cross a b c≠v)
    {c d : Plane} (hc : c∈U) (hd : d∈U) :
    sameAbs U v c d ↔ same U v c d := by
  have flip (p q r : Plane) : cross q p r = -cross p q r := by dsimp [cross];ring
  constructor
  · intro equ a ha b hb
    have small (z : Plane) (hz : z∈U) : |cross z c d|<v := by
      apply (equ z hz c hc).mp
      simpa [cross] using hv
    have lac := abs_lt.mp (small a ha)
    have lbc := abs_lt.mp (small b hb)
    have spread := four_point a b c d
    have flags := equ a ha b hb
    have n₁ := avoid a ha b hb c hc
    have n₂ := avoid a ha b hb d hd
    have nf₁ := avoid b hb a ha c hc
    have nf₂ := avoid b hb a ha d hd
    rw [flip] at nf₁ nf₂
    rw [abs_lt,abs_lt] at flags
    constructor <;> intro h <;> by_contra! opp <;> grind
  · intro equ a ha b hb
    have pos := equ a ha b hb
    have neg := equ b hb a ha
    rw [flip a b c,flip a b d] at neg
    rw [abs_lt,abs_lt]
    grind

theorem link_transitive {Y : Set Plane} {t : ℝ}
    (small : ∀ a∈Y, ∀ b∈Y, ∀ c∈Y, |cross a b c|<t)
    (x : Plane) {a b c : Plane} (ha : a∈Y) (hb : b∈Y) (hc : c∈Y)
    (ab : t<cross x a b) (bc : t<cross x b c) : t<cross x a c := by
  have bound := (abs_lt.mp (small a ha b hb c hc)).2
  linarith only [four_point x a b c,bound,ab,bc]

end UnsignedTriangleCells

#print axioms UnsignedTriangleCells.unsigned_iff_signed
#print axioms UnsignedTriangleCells.link_transitive
