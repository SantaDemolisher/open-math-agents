import SparseProductExponent
import FourteenFactors0
import FourteenFactors1
import FourteenFactors2
import FourteenFactors3
import FourteenFactors4
import FourteenFactors5
namespace FourteenTwoBlocks
open OMA.S_oeis_a261593 A261593Weight
theorem product_two_excluded {a b : ℕ} (oa : Odd a) (ob : Odd b) (na : 1<a) (nb : 1<b)
    (input : s2 a+s2 b=14) (product : s2 (a*b)=2) :
    s2 (a^2)+s2 (a*b)+s2 (b^2)≠14 := by
  obtain ⟨r,h⟩ := odd_weight_two_form (oa.mul ob) product
  have cap := weight_fourteen_product_exponent oa ob na nb h input
  rw [product]
  interval_cases r
  · exact factorsAt0 h input
  · exact factorsAt1 h input
  · exact factorsAt2 h input
  · exact factorsAt3 h input
  · exact factorsAt4 h input
  · exact factorsAt5 h input
  · exact factorsAt6 h input
  · exact factorsAt7 h input
  · exact factorsAt8 h input
  · exact factorsAt9 h input
  · exact factorsAt10 h input
  · exact factorsAt11 h input
  · exact factorsAt12 h input
  · exact factorsAt13 h input
  · exact factorsAt14 h input
  · exact factorsAt15 h input
  · exact factorsAt16 h input
  · exact factorsAt17 h input
  · exact factorsAt18 h input
  · exact factorsAt19 h input
  · exact factorsAt20 h input
  · exact factorsAt21 h input
  · exact factorsAt22 h input
  · exact factorsAt23 h input
  · exact factorsAt24 h input
  · exact factorsAt25 h input
  · exact factorsAt26 h input
  · exact factorsAt27 h input
  · exact factorsAt28 h input
  · exact factorsAt29 h input
  · exact factorsAt30 h input
  · exact factorsAt31 h input
  · exact factorsAt32 h input
  · exact factorsAt33 h input
  · exact factorsAt34 h input
  · exact factorsAt35 h input
  · exact factorsAt36 h input
  · exact factorsAt37 h input
  · exact factorsAt38 h input
  · exact factorsAt39 h input
  · exact factorsAt40 h input
  · exact factorsAt41 h input
  · exact factorsAt42 h input
  · exact factorsAt43 h input
  · exact factorsAt44 h input
  · exact factorsAt45 h input
  · exact factorsAt46 h input
  · exact factorsAt47 h input
  · exact factorsAt48 h input
  · exact factorsAt49 h input
  · exact factorsAt50 h input
  · exact factorsAt51 h input
  · exact factorsAt52 h input
  · exact factorsAt53 h input
  · exact factorsAt54 h input
  · exact factorsAt55 h input
  · exact factorsAt56 h input
  · exact factorsAt57 h input
  · exact factorsAt58 h input
end FourteenTwoBlocks
#print axioms FourteenTwoBlocks.product_two_excluded
