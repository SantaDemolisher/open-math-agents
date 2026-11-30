import SevenSupportMinimum14

namespace SevenSupportMinimum14

theorem except2 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h3 h8
  unfold tied at h4 h5 h7
  rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> rcases h7 with h7 | h7 | h7 <;> omega

theorem except3 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h5 h8
  unfold tied at h4 h7
  rcases h4 with h4 | h4 | h4 <;> rcases h7 with h7 | h7 | h7 <;> omega

theorem except4 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h7 h9
  unfold tied at h5 h8
  rcases h5 with h5 | h5 | h5 <;> rcases h8 with h8 | h8 | h8 <;> omega

theorem except5 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h3 h8
  unfold tied at h4 h7
  rcases h4 with h4 | h4 | h4 <;> rcases h7 with h7 | h7 | h7 <;> omega

theorem except7 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h4 h9
  unfold tied at h5 h8
  rcases h5 with h5 | h5 | h5 <;> rcases h8 with h8 | h8 | h8 <;> omega

theorem except8 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h9 : (t3+t6+1)=(t4+t5+1))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h3 h5
  unfold tied at h4 h7
  rcases h4 with h4 | h4 | h4 <;> rcases h7 with h7 | h7 | h7 <;> omega

theorem except9 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h10 : (t4+t6+1)=(t5+t5)) : False := by
  clear h4 h7
  unfold tied at h5 h8
  rcases h5 with h5 | h5 | h5 <;> rcases h8 with h8 | h8 | h8 <;> omega

theorem except10 {t0 t1 t2 t3 t4 t5 t6 : ℕ}
    (h2 : (t0+t2+1)=(t1+t1))
    (h3 : (t0+t3+1)=(t1+t2+1))
    (h4 : tied (t0+t4+1) (t1+t3+1) (t2+t2))
    (h5 : tied (t0+t5+1) (t1+t4+1) (t2+t3+1))
    (h7 : tied (t1+t6+1) (t2+t5+1) (t3+t4+1))
    (h8 : tied (t2+t6+1) (t3+t5+1) (t4+t4))
    (h9 : (t3+t6+1)=(t4+t5+1)) : False := by
  clear h4 h9
  unfold tied at h5 h7 h8
  rcases h5 with h5 | h5 | h5 <;> rcases h7 with h7 | h7 | h7 <;> rcases h8 with h8 | h8 | h8 <;> omega

end SevenSupportMinimum14
