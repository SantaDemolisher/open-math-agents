import FourteenPrimeTable
import FactorPairsVerifier
namespace FourteenTwoBlocks
open FourteenPrimeTable OMA.S_oeis_a261593
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
theorem factorsAt0 {a b : ℕ} (h : a*b=1+2^0) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[2]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
theorem factorsAt1 {a b : ℕ} (h : a*b=1+2^1) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
theorem factorsAt2 {a b : ℕ} (h : a*b=1+2^2) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
theorem factorsAt3 {a b : ℕ} (h : a*b=1+2^3) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 3]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
theorem factorsAt4 {a b : ℕ} (h : a*b=1+2^4) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[17]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · norm_num
theorem factorsAt5 {a b : ℕ} (h : a*b=1+2^5) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 11]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
theorem factorsAt6 {a b : ℕ} (h : a*b=1+2^6) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5, 13]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
theorem factorsAt7 {a b : ℕ} (h : a*b=1+2^7) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 43]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num
theorem factorsAt8 {a b : ℕ} (h : a*b=1+2^8) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[257]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · exact prime257
theorem factorsAt9 {a b : ℕ} (h : a*b=1+2^9) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 3, 3, 19]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
end FourteenTwoBlocks
