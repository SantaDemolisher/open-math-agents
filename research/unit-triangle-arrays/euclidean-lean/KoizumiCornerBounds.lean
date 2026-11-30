import Mathlib

namespace KoizumiCornerBounds

abbrev Site := ℤ × ℤ
abbrev Bits := Fin 2 × Fin 2

def site (p : Bits) : Site := (p.1.val,p.2.val)
def det (a b c : Site) : ℤ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def span (x y z : ℤ) := max x (max y z) - min x (min y z)
def widthSum (a b c : Site) := span a.1 b.1 c.1 + span a.2 b.2 c.2

private def lin (e f g : Fin 2) (x y z : ℤ) : ℤ :=
  (e.val:ℤ)*(y-z)+(f.val:ℤ)*(z-x)+(g.val:ℤ)*(x-y)

private theorem lin_range (e f g : Fin 2) (x y z : ℤ) :
    |lin e f g x y z| ≤ span x y z := by
  rw [abs_le]
  fin_cases e <;> fin_cases f <;> fin_cases g <;>
    norm_num [lin,span] <;> omega

private theorem square_range : ∀ e f g : Bits, |det (site e) (site f) (site g)| ≤ 1 := by
  decide

/-- Corner triangles have integral doubled areas. Their error in doubled area
is at most the sum of the two axis spans plus one. -/
theorem corner_bound (a b c : Site) (e f g : Bits) :
    |det (a+site e) (b+site f) (c+site g)-det a b c| ≤ widthSum a b c + 1 := by
  let X := lin e.1 f.1 g.1 a.2 b.2 c.2
  let Y := lin e.2 f.2 g.2 a.1 b.1 c.1
  let Z := det (site e) (site f) (site g)
  have eq : det (a+site e) (b+site f) (c+site g)-det a b c=X-Y+Z := by
    dsimp [det,site,X,Y,Z,lin];ring
  rw [eq]
  have hx : |X| ≤ span a.2 b.2 c.2 := lin_range .. 
  have hy : |Y| ≤ span a.1 b.1 c.1 := lin_range ..
  have hz : |Z| ≤ 1 := square_range ..
  unfold widthSum
  linarith only [abs_add_le (X-Y) Z,abs_sub X Y,hx,hy,hz]

/-- Slotwise corner rounding preserves either weak side of an integer
target under the exact axis-span gap on the original sites. -/
theorem corner_side (a b c : Site) (e f g : Bits) (T : ℤ) :
    (det a b c + widthSum a b c < T →
       det (a+site e) (b+site f) (c+site g) ≤ T) ∧
    (T < det a b c - widthSum a b c →
       T ≤ det (a+site e) (b+site f) (c+site g)) := by
  have h := (abs_le.mp (corner_bound a b c e f g))
  omega

end KoizumiCornerBounds
