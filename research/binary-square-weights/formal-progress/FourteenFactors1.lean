import FourteenPrimeTable
import FactorPairsVerifier
namespace FourteenTwoBlocks
open FourteenPrimeTable OMA.S_oeis_a261593
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
theorem factorsAt10 {a b : ℕ} (h : a*b=1+2^10) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5, 5, 41]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
theorem factorsAt11 {a b : ℕ} (h : a*b=1+2^11) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 683]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime683
theorem factorsAt12 {a b : ℕ} (h : a*b=1+2^12) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[17, 241]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime241
theorem factorsAt13 {a b : ℕ} (h : a*b=1+2^13) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 2731]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime2731
theorem factorsAt14 {a b : ℕ} (h : a*b=1+2^14) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5, 29, 113]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
theorem factorsAt15 {a b : ℕ} (h : a*b=1+2^15) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 3, 11, 331]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime331
theorem factorsAt16 {a b : ℕ} (h : a*b=1+2^16) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[65537]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl
  · exact prime65537
theorem factorsAt17 {a b : ℕ} (h : a*b=1+2^17) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 43691]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime43691
theorem factorsAt18 {a b : ℕ} (h : a*b=1+2^18) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5, 13, 37, 109]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
theorem factorsAt19 {a b : ℕ} (h : a*b=1+2^19) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 174763]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime174763
end FourteenTwoBlocks
