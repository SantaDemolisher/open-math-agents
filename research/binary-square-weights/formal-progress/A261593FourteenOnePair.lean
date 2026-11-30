import SparseProductExponent
import FourteenPrimeTable
import FactorPairsVerifier
import A261593FourteenOneMod

namespace A261593Fourteen
open FourteenTwoBlocks FourteenPrimeTable OMA.S_oeis_a261593 A261593Weight

private def candidates : List (ℕ×ℕ) := [(3,174763),(9,233017),(513,261633),(131585,130561)]

private def pass (a b : ℕ) : Bool := decide (digitWeight a+digitWeight b≠12 ∨ 5 < digitWeight (a^2) ∨ (a,b)∈candidates)

private theorem verified {ps : List ℕ} (hp : ∀ q∈ps, Nat.Prime q)
    (hc : ((factorPairs ps).all fun f => pass f.1 f.2)=true) {a b : ℕ}
    (h : a*b=ps.prod) (w : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  have hit := List.all_eq_true.mp hc (a,b) (includes_factors ps hp h)
  change pass a b=true at hit
  simp only [pass,decide_eq_true_eq,digitWeight_eq] at hit
  exact (hit.resolve_left (by omega)).resolve_left (by omega)

set_option maxRecDepth 24000
private theorem at0 {a b : ℕ} (h : a*b=1+2^0) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[2]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
private theorem at1 {a b : ℕ} (h : a*b=1+2^1) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
private theorem at2 {a b : ℕ} (h : a*b=1+2^2) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[5]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
private theorem at3 {a b : ℕ} (h : a*b=1+2^3) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 3]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
private theorem at4 {a b : ℕ} (h : a*b=1+2^4) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[17]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
private theorem at5 {a b : ℕ} (h : a*b=1+2^5) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 11]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
private theorem at6 {a b : ℕ} (h : a*b=1+2^6) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[5, 13]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
private theorem at7 {a b : ℕ} (h : a*b=1+2^7) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 43]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
private theorem at8 {a b : ℕ} (h : a*b=1+2^8) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[257]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · exact prime257
private theorem at9 {a b : ℕ} (h : a*b=1+2^9) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 3, 3, 19]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
private theorem at10 {a b : ℕ} (h : a*b=1+2^10) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[5, 5, 41]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
private theorem at11 {a b : ℕ} (h : a*b=1+2^11) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 683]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime683
private theorem at12 {a b : ℕ} (h : a*b=1+2^12) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[17, 241]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime241
private theorem at13 {a b : ℕ} (h : a*b=1+2^13) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 2731]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime2731
private theorem at14 {a b : ℕ} (h : a*b=1+2^14) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[5, 29, 113]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
private theorem at15 {a b : ℕ} (h : a*b=1+2^15) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 3, 11, 331]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime331
private theorem at16 {a b : ℕ} (h : a*b=1+2^16) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[65537]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · exact prime65537
private theorem at17 {a b : ℕ} (h : a*b=1+2^17) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 43691]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime43691
private theorem at18 {a b : ℕ} (h : a*b=1+2^18) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[5, 13, 37, 109]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
private theorem at19 {a b : ℕ} (h : a*b=1+2^19) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 174763]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime174763
private theorem at20 {a b : ℕ} (h : a*b=1+2^20) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[17, 61681]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime61681
private theorem at21 {a b : ℕ} (h : a*b=1+2^21) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 3, 43, 5419]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime5419
private theorem at22 {a b : ℕ} (h : a*b=1+2^22) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[5, 397, 2113]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime397
  · exact prime2113
private theorem at23 {a b : ℕ} (h : a*b=1+2^23) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 2796203]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime2796203
private theorem at24 {a b : ℕ} (h : a*b=1+2^24) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[97, 257, 673]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime257
  · exact prime673
private theorem at25 {a b : ℕ} (h : a*b=1+2^25) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 11, 251, 4051]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime251
  · exact prime4051
private theorem at26 {a b : ℕ} (h : a*b=1+2^26) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[5, 53, 157, 1613]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime157
  · exact prime1613
private theorem at27 {a b : ℕ} (h : a*b=1+2^27) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 3, 3, 3, 19, 87211]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime87211
private theorem at28 {a b : ℕ} (h : a*b=1+2^28) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[17, 15790321]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime15790321
private theorem at29 {a b : ℕ} (h : a*b=1+2^29) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 59, 3033169]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime3033169
private theorem at30 {a b : ℕ} (h : a*b=1+2^30) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[5, 5, 13, 41, 61, 1321]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime1321
private theorem at31 {a b : ℕ} (h : a*b=1+2^31) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 715827883]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime715827883
private theorem at32 {a b : ℕ} (h : a*b=1+2^32) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[641, 6700417]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime641
  · exact prime6700417
private theorem at33 {a b : ℕ} (h : a*b=1+2^33) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 3, 67, 683, 20857]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime683
  · exact prime20857
private theorem at34 {a b : ℕ} (h : a*b=1+2^34) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[5, 137, 953, 26317]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime137
  · exact prime953
  · exact prime26317
private theorem at35 {a b : ℕ} (h : a*b=1+2^35) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 11, 43, 281, 86171]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime281
  · exact prime86171
private theorem at36 {a b : ℕ} (h : a*b=1+2^36) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[17, 241, 433, 38737]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime241
  · exact prime433
  · exact prime38737
private theorem at37 {a b : ℕ} (h : a*b=1+2^37) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 1777, 25781083]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime1777
  · exact prime25781083
private theorem at38 {a b : ℕ} (h : a*b=1+2^38) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[5, 229, 457, 525313]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime229
  · exact prime457
  · exact prime525313
private theorem at39 {a b : ℕ} (h : a*b=1+2^39) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 3, 2731, 22366891]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime2731
  · exact prime22366891
private theorem at40 {a b : ℕ} (h : a*b=1+2^40) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[257, 4278255361]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime257
  · exact prime4278255361
private theorem at41 {a b : ℕ} (h : a*b=1+2^41) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 83, 8831418697]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime8831418697
private theorem at42 {a b : ℕ} (h : a*b=1+2^42) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[5, 13, 29, 113, 1429, 14449]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime1429
  · exact prime14449
private theorem at43 {a b : ℕ} (h : a*b=1+2^43) (wi : s2 a+s2 b=12) (sq : s2 (a^2) ≤ 5) : (a,b)∈candidates := by
  apply verified (ps:=[3, 2932031007403]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi sq
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime2932031007403

theorem one_pair_impossible {a b : ℕ} (oa : Odd a) (ob : Odd b)
    (ha : 1 < a) (hb : 1 < b) (input : s2 a+s2 b=12)
    (pr : s2 (a*b)=2) (sq : s2 (a^2) ≤ 5) : ¬compatible a b 1 1 := by
  obtain ⟨r,eq⟩ := odd_weight_two_form (oa.mul ob) pr
  have bound := product_exponent oa ob ha hb eq
  have ab : s2 a*s2 b ≤ 36 := by nlinarith [sq_nonneg ((s2 a : ℤ)-s2 b)]
  have cap : r ≤ 43 := by omega
  have listed : (a,b)∈candidates := by
    interval_cases r
    · exact at0 eq input sq
    · exact at1 eq input sq
    · exact at2 eq input sq
    · exact at3 eq input sq
    · exact at4 eq input sq
    · exact at5 eq input sq
    · exact at6 eq input sq
    · exact at7 eq input sq
    · exact at8 eq input sq
    · exact at9 eq input sq
    · exact at10 eq input sq
    · exact at11 eq input sq
    · exact at12 eq input sq
    · exact at13 eq input sq
    · exact at14 eq input sq
    · exact at15 eq input sq
    · exact at16 eq input sq
    · exact at17 eq input sq
    · exact at18 eq input sq
    · exact at19 eq input sq
    · exact at20 eq input sq
    · exact at21 eq input sq
    · exact at22 eq input sq
    · exact at23 eq input sq
    · exact at24 eq input sq
    · exact at25 eq input sq
    · exact at26 eq input sq
    · exact at27 eq input sq
    · exact at28 eq input sq
    · exact at29 eq input sq
    · exact at30 eq input sq
    · exact at31 eq input sq
    · exact at32 eq input sq
    · exact at33 eq input sq
    · exact at34 eq input sq
    · exact at35 eq input sq
    · exact at36 eq input sq
    · exact at37 eq input sq
    · exact at38 eq input sq
    · exact at39 eq input sq
    · exact at40 eq input sq
    · exact at41 eq input sq
    · exact at42 eq input sq
    · exact at43 eq input sq
  have all : (candidates.all fun f => closesOne f.1 f.2)=true := by decide +kernel
  exact closesOne_sound oa ob (List.all_eq_true.mp all (a,b) listed)

end A261593Fourteen
#print axioms A261593Fourteen.one_pair_impossible
