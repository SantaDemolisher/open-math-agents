import A261593FourteenPure3Base
import SparseProductExponent
import FourteenPrimeTable
import FactorPairsVerifier

namespace A261593ThreeFourteen
open OMA.S_oeis_a261593 A261593Weight A261593Fourteen FourteenTwoBlocks FourteenPrimeTable
private def validPair (b c : ℕ) : Bool :=
  decide (digitWeight b+digitWeight c≠13 ∨ digitWeight c ≤ digitWeight (c^2)+2)

private theorem factors_ok {ps : List ℕ} (hp : ∀ q∈ps, Nat.Prime q)
    (tab : ((factorPairs ps).all fun f => validPair f.1 f.2)=true)
    {b c : ℕ} (eq : b*c=ps.prod) (input : s2 b+s2 c=13) :
    s2 c ≤ s2 (c^2)+2 := by
  have hit := List.all_eq_true.mp tab _ (includes_factors ps hp eq)
  change validPair b c=true at hit
  simp only [validPair,decide_eq_true_eq,digitWeight_eq] at hit
  exact hit.resolve_left (not_not.mpr input)

set_option maxRecDepth 16000
private theorem at0 {b c : ℕ} (h : b*c=1+2^0) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[2]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
private theorem at1 {b c : ℕ} (h : b*c=1+2^1) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
private theorem at2 {b c : ℕ} (h : b*c=1+2^2) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
private theorem at3 {b c : ℕ} (h : b*c=1+2^3) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 3]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
private theorem at4 {b c : ℕ} (h : b*c=1+2^4) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[17]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
private theorem at5 {b c : ℕ} (h : b*c=1+2^5) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 11]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
private theorem at6 {b c : ℕ} (h : b*c=1+2^6) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 13]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
private theorem at7 {b c : ℕ} (h : b*c=1+2^7) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 43]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
private theorem at8 {b c : ℕ} (h : b*c=1+2^8) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[257]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · exact prime257
private theorem at9 {b c : ℕ} (h : b*c=1+2^9) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 3, 3, 19]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
private theorem at10 {b c : ℕ} (h : b*c=1+2^10) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 5, 41]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
private theorem at11 {b c : ℕ} (h : b*c=1+2^11) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 683]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime683
private theorem at12 {b c : ℕ} (h : b*c=1+2^12) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[17, 241]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime241
private theorem at13 {b c : ℕ} (h : b*c=1+2^13) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 2731]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime2731
private theorem at14 {b c : ℕ} (h : b*c=1+2^14) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 29, 113]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
private theorem at15 {b c : ℕ} (h : b*c=1+2^15) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 3, 11, 331]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime331
private theorem at16 {b c : ℕ} (h : b*c=1+2^16) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[65537]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · exact prime65537
private theorem at17 {b c : ℕ} (h : b*c=1+2^17) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 43691]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime43691
private theorem at18 {b c : ℕ} (h : b*c=1+2^18) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 13, 37, 109]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
private theorem at19 {b c : ℕ} (h : b*c=1+2^19) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 174763]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime174763
private theorem at20 {b c : ℕ} (h : b*c=1+2^20) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[17, 61681]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime61681
private theorem at21 {b c : ℕ} (h : b*c=1+2^21) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 3, 43, 5419]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime5419
private theorem at22 {b c : ℕ} (h : b*c=1+2^22) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 397, 2113]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime397
  · exact prime2113
private theorem at23 {b c : ℕ} (h : b*c=1+2^23) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 2796203]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime2796203
private theorem at24 {b c : ℕ} (h : b*c=1+2^24) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[97, 257, 673]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime257
  · exact prime673
private theorem at25 {b c : ℕ} (h : b*c=1+2^25) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 11, 251, 4051]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime251
  · exact prime4051
private theorem at26 {b c : ℕ} (h : b*c=1+2^26) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 53, 157, 1613]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime157
  · exact prime1613
private theorem at27 {b c : ℕ} (h : b*c=1+2^27) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 3, 3, 3, 19, 87211]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime87211
private theorem at28 {b c : ℕ} (h : b*c=1+2^28) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[17, 15790321]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime15790321
private theorem at29 {b c : ℕ} (h : b*c=1+2^29) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 59, 3033169]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime3033169
private theorem at30 {b c : ℕ} (h : b*c=1+2^30) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 5, 13, 41, 61, 1321]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime1321
private theorem at31 {b c : ℕ} (h : b*c=1+2^31) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 715827883]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime715827883
private theorem at32 {b c : ℕ} (h : b*c=1+2^32) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[641, 6700417]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime641
  · exact prime6700417
private theorem at33 {b c : ℕ} (h : b*c=1+2^33) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 3, 67, 683, 20857]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime683
  · exact prime20857
private theorem at34 {b c : ℕ} (h : b*c=1+2^34) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 137, 953, 26317]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime137
  · exact prime953
  · exact prime26317
private theorem at35 {b c : ℕ} (h : b*c=1+2^35) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 11, 43, 281, 86171]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime281
  · exact prime86171
private theorem at36 {b c : ℕ} (h : b*c=1+2^36) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[17, 241, 433, 38737]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime241
  · exact prime433
  · exact prime38737
private theorem at37 {b c : ℕ} (h : b*c=1+2^37) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 1777, 25781083]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime1777
  · exact prime25781083
private theorem at38 {b c : ℕ} (h : b*c=1+2^38) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 229, 457, 525313]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime229
  · exact prime457
  · exact prime525313
private theorem at39 {b c : ℕ} (h : b*c=1+2^39) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 3, 2731, 22366891]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime2731
  · exact prime22366891
private theorem at40 {b c : ℕ} (h : b*c=1+2^40) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[257, 4278255361]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime257
  · exact prime4278255361
private theorem at41 {b c : ℕ} (h : b*c=1+2^41) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 83, 8831418697]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime8831418697
private theorem at42 {b c : ℕ} (h : b*c=1+2^42) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 13, 29, 113, 1429, 14449]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime1429
  · exact prime14449
private theorem at43 {b c : ℕ} (h : b*c=1+2^43) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 2932031007403]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime2932031007403
private theorem at44 {b c : ℕ} (h : b*c=1+2^44) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[17, 353, 2931542417]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime353
  · exact prime2931542417
private theorem at45 {b c : ℕ} (h : b*c=1+2^45) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 3, 3, 11, 19, 331, 18837001]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime331
  · exact prime18837001
private theorem at46 {b c : ℕ} (h : b*c=1+2^46) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 277, 1013, 1657, 30269]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime277
  · exact prime1013
  · exact prime1657
  · exact prime30269
private theorem at47 {b c : ℕ} (h : b*c=1+2^47) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 283, 165768537521]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime283
  · exact prime165768537521
private theorem at48 {b c : ℕ} (h : b*c=1+2^48) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[193, 65537, 22253377]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime193
  · exact prime65537
  · exact prime22253377
private theorem at49 {b c : ℕ} (h : b*c=1+2^49) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[3, 43, 4363953127297]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime4363953127297
private theorem at50 {b c : ℕ} (h : b*c=1+2^50) (wi : s2 b+s2 c=13) : s2 c ≤ s2 (c^2)+2 := by
  apply factors_ok (ps:=[5, 5, 5, 41, 101, 8101, 268501]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime8101
  · exact prime268501

theorem pure_product_three_or_more {b c : ℕ} {u : ℤ} (ob : Odd b) (oc : Odd c) (H : pureState b c u) :
    3 ≤ s2 (b*c) := by
  obtain ⟨wb,wc,wcCap,_,pr2⟩ := pure_limits ob oc H
  obtain ⟨input,budget⟩ := H
  have pb : 0 < b := by have := Nat.odd_iff.mp ob; omega
  have pc : 0 < c := by have := Nat.odd_iff.mp oc; omega
  have na : 1 < b := by by_contra! z; interval_cases b <;> norm_num [s2] at wb
  have nc : 1 < c := by by_contra! z; interval_cases c <;> norm_num [s2] at wc
  have wm : 0 < shiftWeight (b^2) c u := by unfold shiftWeight; apply weight_pos_of_pos; positivity
  by_contra! small
  have pr : s2 (b*c)=2 := by omega
  obtain ⟨r,eq⟩ := odd_weight_two_form (ob.mul oc) pr
  have bd := product_exponent ob oc na nc eq
  have mult : s2 b*s2 c ≤ 42 := by
    interval_cases (s2 c) <;> omega
  have cap : r ≤ 50 := by omega
  have lower : s2 c ≤ s2 (c^2)+2 := by
    interval_cases r
    · exact at0 eq input
    · exact at1 eq input
    · exact at2 eq input
    · exact at3 eq input
    · exact at4 eq input
    · exact at5 eq input
    · exact at6 eq input
    · exact at7 eq input
    · exact at8 eq input
    · exact at9 eq input
    · exact at10 eq input
    · exact at11 eq input
    · exact at12 eq input
    · exact at13 eq input
    · exact at14 eq input
    · exact at15 eq input
    · exact at16 eq input
    · exact at17 eq input
    · exact at18 eq input
    · exact at19 eq input
    · exact at20 eq input
    · exact at21 eq input
    · exact at22 eq input
    · exact at23 eq input
    · exact at24 eq input
    · exact at25 eq input
    · exact at26 eq input
    · exact at27 eq input
    · exact at28 eq input
    · exact at29 eq input
    · exact at30 eq input
    · exact at31 eq input
    · exact at32 eq input
    · exact at33 eq input
    · exact at34 eq input
    · exact at35 eq input
    · exact at36 eq input
    · exact at37 eq input
    · exact at38 eq input
    · exact at39 eq input
    · exact at40 eq input
    · exact at41 eq input
    · exact at42 eq input
    · exact at43 eq input
    · exact at44 eq input
    · exact at45 eq input
    · exact at46 eq input
    · exact at47 eq input
    · exact at48 eq input
    · exact at49 eq input
    · exact at50 eq input
  omega

end A261593ThreeFourteen
#print axioms A261593ThreeFourteen.pure_product_three_or_more
