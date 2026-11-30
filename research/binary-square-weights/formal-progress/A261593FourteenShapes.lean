import A261593ThreeAP
import A261593FourSupport

namespace A261593Fourteen
open A261593Polynomial OMA.S_oeis_a261593 A261593Weight Polynomial

private theorem square_raw (u v w a b c d : ℕ) :
    (fourMonomials u v w a b c d)^2=monomialList [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)),(u+u,b^2),(u+v,2*(b*c)),(u+w,2*(b*d)),(v+v,c^2),(v+w,2*(c*d)),(w+w,d^2)] := by
  simp only [fourMonomials,monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    ←Polynomial.C_mul_X_pow_eq_monomial,pow_add,pow_zero,mul_one,add_zero,map_pow,map_add,map_mul,map_ofNat]
  ring


private def productLower (x y : ℕ) : ℕ :=
  if x=1 then y else if y=1 then x else 2

private theorem product_bound {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    productLower (s2 a) (s2 b) ≤ s2 (a*b) := by
  by_cases x : s2 a=1
  · simp [productLower,x,weight_mul_of_one x b]
  by_cases y : s2 b=1
  · rw [mul_comm a b, weight_mul_of_one y a]
    simp [productLower,x,y]
  have pos := weight_pos_of_pos ha
  simpa [productLower,x,y] using weight_product_ge_two (a:=a) (b:=b) (by omega) hb

private theorem exclude0 {u v w a b c d : ℕ}
    (hu : 0<u) (hv : u<v) (hw : v<w) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hin : s2 a+s2 b+s2 c+s2 d=14) (hout : coefficientWeight ((fourMonomials u v w a b c d)^2)=14)
    (h0 : ¬(v=u+u)) (h1 : ¬(w=u+u)) (h2 : ¬(w=u+v)) (h3 : ¬(w=v+v)) (h4 : ¬(u+w=v+v)) : False := by
  rw [square_raw] at hout
  rw [coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)] at hout
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,double_weight] at hout
  have pos0 := weight_pos_of_pos (show 0<a^2 by positivity)
  have pos1 := weight_pos_of_pos (show 0<a*b by positivity)
  have pos2 := weight_pos_of_pos (show 0<a*c by positivity)
  have pos3 := weight_pos_of_pos (show 0<a*d by positivity)
  have pos4 := weight_pos_of_pos (show 0<b^2 by positivity)
  have pos5 := weight_pos_of_pos (show 0<b*c by positivity)
  have pos6 := weight_pos_of_pos (show 0<b*d by positivity)
  have pos7 := weight_pos_of_pos (show 0<c^2 by positivity)
  have pos8 := weight_pos_of_pos (show 0<c*d by positivity)
  have pos9 := weight_pos_of_pos (show 0<d^2 by positivity)
  have selfa := weight_pos_of_pos ha
  have selfb := weight_pos_of_pos hb
  have selfc := weight_pos_of_pos hc
  have selfd := weight_pos_of_pos hd
  have L0 := product_bound ha ha
  rw [←pow_two] at L0
  have L1 := product_bound ha hb
  have L2 := product_bound ha hc
  have L3 := product_bound ha hd
  have L4 := product_bound hb hb
  rw [←pow_two] at L4
  have L5 := product_bound hb hc
  have L6 := product_bound hb hd
  have L7 := product_bound hc hc
  rw [←pow_two] at L7
  have L8 := product_bound hc hd
  have L9 := product_bound hd hd
  rw [←pow_two] at L9
  by_cases ea : s2 a=1 <;> by_cases eb : s2 b=1 <;> by_cases ec : s2 c=1 <;> by_cases ed : s2 d=1 <;>
    simp only [productLower,ea,eb,ec,ed,if_true,if_false] at L0 L1 L2 L3 L4 L5 L6 L7 L8 L9 <;> omega

private theorem exclude1 {u v w a b c d : ℕ}
    (hu : 0<u) (hv : u<v) (hw : v<w) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hin : s2 a+s2 b+s2 c+s2 d=14) (hout : coefficientWeight ((fourMonomials u v w a b c d)^2)=14)
    (h0 : v=u+u) (h1 : ¬(w=u+u)) (h2 : ¬(w=u+v)) (h3 : ¬(w=v+v)) (h4 : ¬(u+w=v+v)) : False := by
  rw [square_raw] at hout
  have grouped : monomialList [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)),(u+u,b^2),(u+v,2*(b*c)),(u+w,2*(b*d)),(v+v,c^2),(v+w,2*(c*d)),(w+w,d^2)] = monomialList [(0,a^2),(u,2*(a*b)),(v,2*(a*c)+b^2),(w,2*(a*d)),(u+v,2*(b*c)),(u+w,2*(b*d)),(v+v,c^2),(v+w,2*(c*d)),(w+w,d^2)] := by
    simp only [monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,map_add]
    rw [h0]
    abel
  rw [grouped] at hout
  rw [coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)] at hout
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,double_weight] at hout
  have pos0 := weight_pos_of_pos (show 0<a^2 by positivity)
  have pos1 := weight_pos_of_pos (show 0<a*b by positivity)
  have pos2 := weight_pos_of_pos (show 0<2*(a*c)+b^2 by positivity)
  have pos3 := weight_pos_of_pos (show 0<a*d by positivity)
  have pos5 := weight_pos_of_pos (show 0<b*c by positivity)
  have pos6 := weight_pos_of_pos (show 0<b*d by positivity)
  have pos7 := weight_pos_of_pos (show 0<c^2 by positivity)
  have pos8 := weight_pos_of_pos (show 0<c*d by positivity)
  have pos9 := weight_pos_of_pos (show 0<d^2 by positivity)
  have selfa := weight_pos_of_pos ha
  have selfb := weight_pos_of_pos hb
  have selfc := weight_pos_of_pos hc
  have selfd := weight_pos_of_pos hd
  have L0 := product_bound ha ha
  rw [←pow_two] at L0
  have L1 := product_bound ha hb
  have L3 := product_bound ha hd
  have L5 := product_bound hb hc
  have L6 := product_bound hb hd
  have L7 := product_bound hc hc
  rw [←pow_two] at L7
  have L8 := product_bound hc hd
  have L9 := product_bound hd hd
  rw [←pow_two] at L9
  by_cases ea : s2 a=1 <;> by_cases eb : s2 b=1 <;> by_cases ec : s2 c=1 <;> by_cases ed : s2 d=1 <;>
    simp only [productLower,ea,eb,ec,ed,if_true,if_false] at L0 L1 L3 L5 L6 L7 L8 L9 <;> omega

private theorem exclude2 {u v w a b c d : ℕ}
    (hu : 0<u) (hv : u<v) (hw : v<w) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hin : s2 a+s2 b+s2 c+s2 d=14) (hout : coefficientWeight ((fourMonomials u v w a b c d)^2)=14)
    (h0 : ¬(v=u+u)) (h1 : w=u+u) (h2 : ¬(w=u+v)) (h3 : ¬(w=v+v)) (h4 : ¬(u+w=v+v)) : False := by
  rw [square_raw] at hout
  have grouped : monomialList [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)),(u+u,b^2),(u+v,2*(b*c)),(u+w,2*(b*d)),(v+v,c^2),(v+w,2*(c*d)),(w+w,d^2)] = monomialList [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)+b^2),(u+v,2*(b*c)),(u+w,2*(b*d)),(v+v,c^2),(v+w,2*(c*d)),(w+w,d^2)] := by
    simp only [monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,map_add]
    rw [h1]
    abel
  rw [grouped] at hout
  rw [coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)] at hout
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,double_weight] at hout
  have pos0 := weight_pos_of_pos (show 0<a^2 by positivity)
  have pos1 := weight_pos_of_pos (show 0<a*b by positivity)
  have pos2 := weight_pos_of_pos (show 0<a*c by positivity)
  have pos3 := weight_pos_of_pos (show 0<2*(a*d)+b^2 by positivity)
  have pos5 := weight_pos_of_pos (show 0<b*c by positivity)
  have pos6 := weight_pos_of_pos (show 0<b*d by positivity)
  have pos7 := weight_pos_of_pos (show 0<c^2 by positivity)
  have pos8 := weight_pos_of_pos (show 0<c*d by positivity)
  have pos9 := weight_pos_of_pos (show 0<d^2 by positivity)
  have selfa := weight_pos_of_pos ha
  have selfb := weight_pos_of_pos hb
  have selfc := weight_pos_of_pos hc
  have selfd := weight_pos_of_pos hd
  have L0 := product_bound ha ha
  rw [←pow_two] at L0
  have L1 := product_bound ha hb
  have L2 := product_bound ha hc
  have L5 := product_bound hb hc
  have L6 := product_bound hb hd
  have L7 := product_bound hc hc
  rw [←pow_two] at L7
  have L8 := product_bound hc hd
  have L9 := product_bound hd hd
  rw [←pow_two] at L9
  by_cases ea : s2 a=1 <;> by_cases eb : s2 b=1 <;> by_cases ec : s2 c=1 <;> by_cases ed : s2 d=1 <;>
    simp only [productLower,ea,eb,ec,ed,if_true,if_false] at L0 L1 L2 L5 L6 L7 L8 L9 <;> omega

private theorem exclude3 {u v w a b c d : ℕ}
    (hu : 0<u) (hv : u<v) (hw : v<w) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hin : s2 a+s2 b+s2 c+s2 d=14) (hout : coefficientWeight ((fourMonomials u v w a b c d)^2)=14)
    (h0 : ¬(v=u+u)) (h1 : ¬(w=u+u)) (h2 : w=u+v) (h3 : ¬(w=v+v)) (h4 : ¬(u+w=v+v)) : False := by
  rw [square_raw] at hout
  have grouped : monomialList [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)),(u+u,b^2),(u+v,2*(b*c)),(u+w,2*(b*d)),(v+v,c^2),(v+w,2*(c*d)),(w+w,d^2)] = monomialList [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)+2*(b*c)),(u+u,b^2),(u+w,2*(b*d)),(v+v,c^2),(v+w,2*(c*d)),(w+w,d^2)] := by
    simp only [monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,map_add]
    rw [h2]
    abel
  rw [grouped] at hout
  rw [coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)] at hout
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,double_weight] at hout
  have pos0 := weight_pos_of_pos (show 0<a^2 by positivity)
  have pos1 := weight_pos_of_pos (show 0<a*b by positivity)
  have pos2 := weight_pos_of_pos (show 0<a*c by positivity)
  have pos3 := weight_pos_of_pos (show 0<2*(a*d)+2*(b*c) by positivity)
  have pos4 := weight_pos_of_pos (show 0<b^2 by positivity)
  have pos6 := weight_pos_of_pos (show 0<b*d by positivity)
  have pos7 := weight_pos_of_pos (show 0<c^2 by positivity)
  have pos8 := weight_pos_of_pos (show 0<c*d by positivity)
  have pos9 := weight_pos_of_pos (show 0<d^2 by positivity)
  have selfa := weight_pos_of_pos ha
  have selfb := weight_pos_of_pos hb
  have selfc := weight_pos_of_pos hc
  have selfd := weight_pos_of_pos hd
  have L0 := product_bound ha ha
  rw [←pow_two] at L0
  have L1 := product_bound ha hb
  have L2 := product_bound ha hc
  have L4 := product_bound hb hb
  rw [←pow_two] at L4
  have L6 := product_bound hb hd
  have L7 := product_bound hc hc
  rw [←pow_two] at L7
  have L8 := product_bound hc hd
  have L9 := product_bound hd hd
  rw [←pow_two] at L9
  by_cases ea : s2 a=1 <;> by_cases eb : s2 b=1 <;> by_cases ec : s2 c=1 <;> by_cases ed : s2 d=1 <;>
    simp only [productLower,ea,eb,ec,ed,if_true,if_false] at L0 L1 L2 L4 L6 L7 L8 L9 <;> omega

private theorem exclude4 {u v w a b c d : ℕ}
    (hu : 0<u) (hv : u<v) (hw : v<w) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hin : s2 a+s2 b+s2 c+s2 d=14) (hout : coefficientWeight ((fourMonomials u v w a b c d)^2)=14)
    (h0 : ¬(v=u+u)) (h1 : ¬(w=u+u)) (h2 : ¬(w=u+v)) (h3 : w=v+v) (h4 : ¬(u+w=v+v)) : False := by
  rw [square_raw] at hout
  have grouped : monomialList [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)),(u+u,b^2),(u+v,2*(b*c)),(u+w,2*(b*d)),(v+v,c^2),(v+w,2*(c*d)),(w+w,d^2)] = monomialList [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)+c^2),(u+u,b^2),(u+v,2*(b*c)),(u+w,2*(b*d)),(v+w,2*(c*d)),(w+w,d^2)] := by
    simp only [monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,map_add]
    rw [h3]
    abel
  rw [grouped] at hout
  rw [coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)] at hout
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,double_weight] at hout
  have pos0 := weight_pos_of_pos (show 0<a^2 by positivity)
  have pos1 := weight_pos_of_pos (show 0<a*b by positivity)
  have pos2 := weight_pos_of_pos (show 0<a*c by positivity)
  have pos3 := weight_pos_of_pos (show 0<2*(a*d)+c^2 by positivity)
  have pos4 := weight_pos_of_pos (show 0<b^2 by positivity)
  have pos5 := weight_pos_of_pos (show 0<b*c by positivity)
  have pos6 := weight_pos_of_pos (show 0<b*d by positivity)
  have pos8 := weight_pos_of_pos (show 0<c*d by positivity)
  have pos9 := weight_pos_of_pos (show 0<d^2 by positivity)
  have selfa := weight_pos_of_pos ha
  have selfb := weight_pos_of_pos hb
  have selfc := weight_pos_of_pos hc
  have selfd := weight_pos_of_pos hd
  have L0 := product_bound ha ha
  rw [←pow_two] at L0
  have L1 := product_bound ha hb
  have L2 := product_bound ha hc
  have L4 := product_bound hb hb
  rw [←pow_two] at L4
  have L5 := product_bound hb hc
  have L6 := product_bound hb hd
  have L8 := product_bound hc hd
  have L9 := product_bound hd hd
  rw [←pow_two] at L9
  by_cases ea : s2 a=1 <;> by_cases eb : s2 b=1 <;> by_cases ec : s2 c=1 <;> by_cases ed : s2 d=1 <;>
    simp only [productLower,ea,eb,ec,ed,if_true,if_false] at L0 L1 L2 L4 L5 L6 L8 L9 <;> omega

private theorem exclude5 {u v w a b c d : ℕ}
    (hu : 0<u) (hv : u<v) (hw : v<w) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hin : s2 a+s2 b+s2 c+s2 d=14) (hout : coefficientWeight ((fourMonomials u v w a b c d)^2)=14)
    (h0 : ¬(v=u+u)) (h1 : ¬(w=u+u)) (h2 : ¬(w=u+v)) (h3 : ¬(w=v+v)) (h4 : u+w=v+v) : False := by
  rw [square_raw] at hout
  have grouped : monomialList [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)),(u+u,b^2),(u+v,2*(b*c)),(u+w,2*(b*d)),(v+v,c^2),(v+w,2*(c*d)),(w+w,d^2)] = monomialList [(0,a^2),(u,2*(a*b)),(v,2*(a*c)),(w,2*(a*d)),(u+u,b^2),(u+v,2*(b*c)),(u+w,2*(b*d)+c^2),(v+w,2*(c*d)),(w+w,d^2)] := by
    simp only [monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,map_add]
    rw [h4]
    abel
  rw [grouped] at hout
  rw [coefficientWeight_monomialList _ (by simp [List.nodup_cons]; omega)] at hout
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,double_weight] at hout
  have pos0 := weight_pos_of_pos (show 0<a^2 by positivity)
  have pos1 := weight_pos_of_pos (show 0<a*b by positivity)
  have pos2 := weight_pos_of_pos (show 0<a*c by positivity)
  have pos3 := weight_pos_of_pos (show 0<a*d by positivity)
  have pos4 := weight_pos_of_pos (show 0<b^2 by positivity)
  have pos5 := weight_pos_of_pos (show 0<b*c by positivity)
  have pos6 := weight_pos_of_pos (show 0<2*(b*d)+c^2 by positivity)
  have pos8 := weight_pos_of_pos (show 0<c*d by positivity)
  have pos9 := weight_pos_of_pos (show 0<d^2 by positivity)
  have selfa := weight_pos_of_pos ha
  have selfb := weight_pos_of_pos hb
  have selfc := weight_pos_of_pos hc
  have selfd := weight_pos_of_pos hd
  have L0 := product_bound ha ha
  rw [←pow_two] at L0
  have L1 := product_bound ha hb
  have L2 := product_bound ha hc
  have L3 := product_bound ha hd
  have L4 := product_bound hb hb
  rw [←pow_two] at L4
  have L5 := product_bound hb hc
  have L8 := product_bound hc hd
  have L9 := product_bound hd hd
  rw [←pow_two] at L9
  by_cases ea : s2 a=1 <;> by_cases eb : s2 b=1 <;> by_cases ec : s2 c=1 <;> by_cases ed : s2 d=1 <;>
    simp only [productLower,ea,eb,ec,ed,if_true,if_false] at L0 L1 L2 L3 L4 L5 L8 L9 <;> omega

theorem allowed_shapes {u v w a b c d : ℕ} (hu : 0<u) (hv : u<v) (hw : v<w)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hin : s2 a+s2 b+s2 c+s2 d=14) (hout : coefficientWeight ((fourMonomials u v w a b c d)^2)=14) :
    (v=2*u ∧ w=3*u) ∨ (v=2*u ∧ w=4*u) ∨ (u=2*(v-u) ∧ v=3*(v-u) ∧ w=4*(v-u)) := by
  by_cases h0 : v=u+u
  · by_cases h1 : w=u+u
    · by_cases h2 : w=u+v
      · by_cases h3 : w=v+v
        · by_cases h4 : u+w=v+v
          · omega
          · omega
        · by_cases h4 : u+w=v+v
          · omega
          · omega
      · by_cases h3 : w=v+v
        · by_cases h4 : u+w=v+v
          · omega
          · omega
        · by_cases h4 : u+w=v+v
          · omega
          · omega
    · by_cases h2 : w=u+v
      · by_cases h3 : w=v+v
        · by_cases h4 : u+w=v+v
          · omega
          · omega
        · by_cases h4 : u+w=v+v
          · omega
          · omega
      · by_cases h3 : w=v+v
        · by_cases h4 : u+w=v+v
          · omega
          · omega
        · by_cases h4 : u+w=v+v
          · omega
          · exact (exclude1 hu hv hw ha hb hc hd hin hout h0 h1 h2 h3 h4).elim
  · by_cases h1 : w=u+u
    · by_cases h2 : w=u+v
      · by_cases h3 : w=v+v
        · by_cases h4 : u+w=v+v
          · omega
          · omega
        · by_cases h4 : u+w=v+v
          · omega
          · omega
      · by_cases h3 : w=v+v
        · by_cases h4 : u+w=v+v
          · omega
          · omega
        · by_cases h4 : u+w=v+v
          · omega
          · exact (exclude2 hu hv hw ha hb hc hd hin hout h0 h1 h2 h3 h4).elim
    · by_cases h2 : w=u+v
      · by_cases h3 : w=v+v
        · by_cases h4 : u+w=v+v
          · omega
          · omega
        · by_cases h4 : u+w=v+v
          · omega
          · exact (exclude3 hu hv hw ha hb hc hd hin hout h0 h1 h2 h3 h4).elim
      · by_cases h3 : w=v+v
        · by_cases h4 : u+w=v+v
          · omega
          · exact (exclude4 hu hv hw ha hb hc hd hin hout h0 h1 h2 h3 h4).elim
        · by_cases h4 : u+w=v+v
          · exact (exclude5 hu hv hw ha hb hc hd hin hout h0 h1 h2 h3 h4).elim
          · exact (exclude0 hu hv hw ha hb hc hd hin hout h0 h1 h2 h3 h4).elim

theorem support_fourteen_reduction {P : ℕ[X]} (h0 : Odd (P.coeff 0))
    (hc : P.support.card=4) (hw : coefficientWeight P=14)
    (hs : coefficientWeight (P^2)=14) : ∃ a b c d : ℕ,
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ s2 a+s2 b+s2 c+s2 d=14 ∧
      (fourAPWeight a b c d=14 ∨ fourHoleWeight a b c d=14) := by
  have zp := Nat.odd_iff.mp h0
  have hz : 0∈P.support := Polynomial.mem_support_iff.mpr (by omega)
  obtain ⟨u,v,w,hu,hv,hw',H⟩ := support_4_ordered P.support hc hz
  let a := P.coeff 0
  let b := P.coeff u
  let c := P.coeff v
  let d := P.coeff w
  have ha : 0 < a := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp hz)
  have hb : 0 < b := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp (show u∈P.support by rw [H]; simp))
  have hcp : 0 < c := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp (show v∈P.support by rw [H]; simp))
  have hd : 0 < d := Nat.pos_of_ne_zero (Polynomial.mem_support_iff.mp (show w∈P.support by rw [H]; simp))
  have PE : P=fourMonomials u v w a b c d := by
    simpa only [fourMonomials,List.map_cons,List.map_nil,a,b,c,d] using polynomial_of_support_list P
      [0,u,v,w] (by simp [List.nodup_cons]; omega) H.symm
  rw [PE] at hw hs
  have Win := coefficientWeight_monomialList [(0,a),(u,b),(v,c),(w,d)] (by simp [List.nodup_cons]; omega)
  change coefficientWeight (fourMonomials u v w a b c d)=s2 a+(s2 b+(s2 c+(s2 d+0))) at Win
  have hin : s2 a+s2 b+s2 c+s2 d=14 := by omega
  rcases allowed_shapes hu hv hw' ha hb hcp hd hin hs with ⟨e,f⟩|⟨e,f⟩|⟨e,f,g⟩
  · have eq : four_ap_polynomial u a b c d=fourMonomials u v w a b c d := by
      simp only [four_ap_polynomial,fourMonomials,show u*2=v by omega,show u*3=w by omega]
    have Q := (four_ap_polynomial_weights u a b c d hu).2
    rw [eq] at Q
    exact ⟨a,b,c,d,ha,hb,hcp,hd,hin,Or.inl (Q.symm.trans hs)⟩
  · have eq : four_hole_polynomial u a b c d=fourMonomials u v w a b c d := by
      simp only [four_hole_polynomial,fourMonomials,show u*2=v by omega,show u*4=w by omega]
    have Q := (four_hole_polynomial_weights u a b c d hu).2
    rw [eq] at Q
    exact ⟨a,b,c,d,ha,hb,hcp,hd,hin,Or.inr (Q.symm.trans hs)⟩
  · let s := v-u
    have eq : four_hole_reflected_polynomial s d c b a=fourMonomials u v w a b c d := by
      simp only [four_hole_reflected_polynomial,fourMonomials,
        show s*2=u by dsimp [s]; omega,show s*3=v by dsimp [s]; omega,show s*4=w by dsimp [s]; omega,
        monomialList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      ac_rfl
    have Q := (four_hole_reflected_polynomial_weights s d c b a (by dsimp [s]; omega)).2
    rw [eq] at Q
    exact ⟨d,c,b,a,hd,hcp,hb,ha,by omega,Or.inr (Q.symm.trans hs)⟩

end A261593Fourteen
#print axioms A261593Fourteen.support_fourteen_reduction
