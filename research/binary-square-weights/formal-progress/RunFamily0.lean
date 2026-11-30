import TwoRunMaximum
import A261593WeightBounds
namespace FourRunFamily
open TwoRuns A261593Weight OMA.S_oeis_a261593
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000 in
theorem law0 (n : ℕ) (hn : 6 ≤ n) :
    let X := number n 3 1
    let Y := number (n+4) (n+2) 1
    s2 (X^2)+s2 (X*Y)+s2 (Y^2)=3*n+9 := by
  dsimp only
  by_cases large : 30 ≤ n
  · let B := (2:ℕ)^n
    let X := number n 3 1
    let Y := number (n+4) (n+2) 1
    change s2 (X^2)+s2 (X*Y)+s2 (Y^2)=_
    have big : 1073741824 ≤ B := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) large
    have Xeq : (X:ℤ)=15*(B:ℤ)-1 := by
      dsimp only [X,B]
      rw [number_cast]
      simp only [pow_add,pow_one,Nat.cast_pow,Nat.cast_ofNat]
      ring
    have Yeq : (Y:ℤ)=128*(B:ℤ)^2-16*(B:ℤ)-1 := by
      dsimp only [Y,B]
      rw [number_cast]
      simp only [pow_add,pow_one,Nat.cast_pow,Nat.cast_ofNat]
      ring
    have lt4096n : (B-4096)<B := by clear * - big; omega
    have cast4096 : (((B-4096):ℕ):ℤ)=(B:ℤ)-4096 := by exact Nat.cast_sub (R:=ℤ) (by omega)
    have w4096n := complement_weight_equation (a:=(B-4096)) (u:=4096) (t:=n) (by decide) (by change (B-4096)+4096=B;omega)
    have bit4096n : s2 (4096-1)=12 := by decide +kernel
    have lt368n : (B-368)<B := by clear * - big; omega
    have cast368 : (((B-368):ℕ):ℤ)=(B:ℤ)-368 := by exact Nat.cast_sub (R:=ℤ) (by omega)
    have w368n := complement_weight_equation (a:=(B-368)) (u:=368) (t:=n) (by decide) (by change (B-368)+368=B;omega)
    have bit368n : s2 (368-1)=7 := by decide +kernel
    have lt30n : (B-30)<B := by clear * - big; omega
    have cast30 : (((B-30):ℕ):ℤ)=(B:ℤ)-30 := by exact Nat.cast_sub (R:=ℤ) (by omega)
    have w30n := complement_weight_equation (a:=(B-30)) (u:=30) (t:=n) (by decide) (by change (B-30)+30=B;omega)
    have bit30n : s2 (30-1)=4 := by decide +kernel
    have lt0p : 0<B := by clear * - big; omega
    have w0p : s2 0=0 := by decide +kernel
    have lt1p : 1<B := by clear * - big; omega
    have w1p : s2 1=1 := by decide +kernel
    have lt32p : 32<B := by clear * - big; omega
    have w32p : s2 32=1 := by decide +kernel
    have lt224p : 224<B := by clear * - big; omega
    have w224p : s2 224=3 := by decide +kernel
    have lt1919p : 1919<B := by clear * - big; omega
    have w1919p : s2 1919=10 := by decide +kernel
    have lt16383p : 16383<B := by clear * - big; omega
    have w16383p : s2 16383=14 := by decide +kernel
    have eq0 : X^2=(1+B*((B-30)+B*224)) := by
      apply (Nat.cast_inj (R:=ℤ)).mp
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Xeq,Yeq,cast30]
      ring
    have sep0 : s2 (X^2)=s2 1+s2 (B-30)+s2 224 := by
      rw [eq0]
      dsimp only [B] at *
      rw [separated_weight lt1p,separated_weight lt30n]
      omega
    have eq1 : X*Y=(1+B*(1+B*((B-368)+B*1919))) := by
      apply (Nat.cast_inj (R:=ℤ)).mp
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Xeq,Yeq,cast368]
      ring
    have sep1 : s2 (X*Y)=s2 1+s2 1+s2 (B-368)+s2 1919 := by
      rw [eq1]
      dsimp only [B] at *
      rw [separated_weight lt1p,separated_weight lt1p,separated_weight lt368n]
      omega
    have eq2 : Y^2=(1+B*(32+B*(0+B*((B-4096)+B*16383)))) := by
      apply (Nat.cast_inj (R:=ℤ)).mp
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Xeq,Yeq,cast4096]
      ring
    have sep2 : s2 (Y^2)=s2 1+s2 32+s2 0+s2 (B-4096)+s2 16383 := by
      rw [eq2]
      dsimp only [B] at *
      rw [separated_weight lt1p,separated_weight lt32p,separated_weight lt0p,separated_weight lt4096n]
      omega
    omega
  · have h : n ≤ 29 := by omega
    interval_cases n <;> decide +kernel
end FourRunFamily
#print axioms FourRunFamily.law0
