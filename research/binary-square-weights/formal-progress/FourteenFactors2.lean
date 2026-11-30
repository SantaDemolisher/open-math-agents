import FourteenPrimeTable
import FactorPairsVerifier
namespace FourteenTwoBlocks
open FourteenPrimeTable OMA.S_oeis_a261593
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
theorem factorsAt20 {a b : ℕ} (h : a*b=1+2^20) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[17, 61681]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime61681
theorem factorsAt21 {a b : ℕ} (h : a*b=1+2^21) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 3, 43, 5419]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime5419
theorem factorsAt22 {a b : ℕ} (h : a*b=1+2^22) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5, 397, 2113]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime397
  · exact prime2113
theorem factorsAt23 {a b : ℕ} (h : a*b=1+2^23) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 2796203]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime2796203
theorem factorsAt24 {a b : ℕ} (h : a*b=1+2^24) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[97, 257, 673]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime257
  · exact prime673
theorem factorsAt25 {a b : ℕ} (h : a*b=1+2^25) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 11, 251, 4051]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime251
  · exact prime4051
theorem factorsAt26 {a b : ℕ} (h : a*b=1+2^26) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5, 53, 157, 1613]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime157
  · exact prime1613
theorem factorsAt27 {a b : ℕ} (h : a*b=1+2^27) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 3, 3, 3, 19, 87211]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime87211
theorem factorsAt28 {a b : ℕ} (h : a*b=1+2^28) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[17, 15790321]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime15790321
theorem factorsAt29 {a b : ℕ} (h : a*b=1+2^29) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 59, 3033169]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime3033169
end FourteenTwoBlocks
