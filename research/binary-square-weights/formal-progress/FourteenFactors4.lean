import FourteenPrimeTable
import FactorPairsVerifier
namespace FourteenTwoBlocks
open FourteenPrimeTable OMA.S_oeis_a261593
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
theorem factorsAt40 {a b : ℕ} (h : a*b=1+2^40) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[257, 4278255361]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime257
  · exact prime4278255361
theorem factorsAt41 {a b : ℕ} (h : a*b=1+2^41) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 83, 8831418697]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime8831418697
theorem factorsAt42 {a b : ℕ} (h : a*b=1+2^42) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5, 13, 29, 113, 1429, 14449]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime1429
  · exact prime14449
theorem factorsAt43 {a b : ℕ} (h : a*b=1+2^43) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 2932031007403]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact prime2932031007403
theorem factorsAt44 {a b : ℕ} (h : a*b=1+2^44) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[17, 353, 2931542417]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime353
  · exact prime2931542417
theorem factorsAt45 {a b : ℕ} (h : a*b=1+2^45) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 3, 3, 11, 19, 331, 18837001]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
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
theorem factorsAt46 {a b : ℕ} (h : a*b=1+2^46) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[5, 277, 1013, 1657, 30269]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · exact prime277
  · exact prime1013
  · exact prime1657
  · exact prime30269
theorem factorsAt47 {a b : ℕ} (h : a*b=1+2^47) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 283, 165768537521]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · exact prime283
  · exact prime165768537521
theorem factorsAt48 {a b : ℕ} (h : a*b=1+2^48) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[193, 65537, 22253377]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime193
  · exact prime65537
  · exact prime22253377
theorem factorsAt49 {a b : ℕ} (h : a*b=1+2^49) (wi : s2 a+s2 b=14) : s2 (a^2)+2+s2 (b^2)≠14 := by
  apply checks_exclude (ps:=[3, 43, 4363953127297]) ?_ (by decide +kernel) (h.trans (by decide +kernel)) wi
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime4363953127297
end FourteenTwoBlocks
