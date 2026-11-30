import FourteenPrimeTable
import FactorPairsVerifier
namespace FourteenTwoBlocks
open FourteenPrimeTable OMA.S_oeis_a261593
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
theorem factorsAt30 {a b : ℕ} (h : a*b=1+2^30) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5, 5, 13, 41, 61, 1321]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime1321
theorem factorsAt31 {a b : ℕ} (h : a*b=1+2^31) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 715827883]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime715827883
theorem factorsAt32 {a b : ℕ} (h : a*b=1+2^32) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[641, 6700417]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime641
  · exact prime6700417
theorem factorsAt33 {a b : ℕ} (h : a*b=1+2^33) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 3, 67, 683, 20857]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime683
  · exact prime20857
theorem factorsAt34 {a b : ℕ} (h : a*b=1+2^34) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5, 137, 953, 26317]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime137
  · exact prime953
  · exact prime26317
theorem factorsAt35 {a b : ℕ} (h : a*b=1+2^35) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 11, 43, 281, 86171]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime281
  · exact prime86171
theorem factorsAt36 {a b : ℕ} (h : a*b=1+2^36) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[17, 241, 433, 38737]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime241
  · exact prime433
  · exact prime38737
theorem factorsAt37 {a b : ℕ} (h : a*b=1+2^37) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 1777, 25781083]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime1777
  · exact prime25781083
theorem factorsAt38 {a b : ℕ} (h : a*b=1+2^38) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5, 229, 457, 525313]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · exact prime229
  · exact prime457
  · exact prime525313
theorem factorsAt39 {a b : ℕ} (h : a*b=1+2^39) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 3, 2731, 22366891]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime2731
  · exact prime22366891
end FourteenTwoBlocks
