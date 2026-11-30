import TwoRunMaximum
import A261593WeightBounds
namespace FourRunFamily
open TwoRuns A261593Weight OMA.S_oeis_a261593
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000 in
theorem law2 (n : ℕ) (hn : 6 ≤ n) :
    let X := number n 3 1
    let Y := number (n+5) (n+3) 1
    s2 (X^2)+s2 (X*Y)+s2 (Y^2)=3*n+11 := by
  dsimp only
  by_cases large : 30 ≤ n
  · let B := (2:ℕ)^n
    let X := number n 3 1
    let Y := number (n+5) (n+3) 1
    change s2 (X^2)+s2 (X*Y)+s2 (Y^2)=_
    have big : 1073741824 ≤ B := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) large
    have Xeq : (X:ℤ)=15*(B:ℤ)-1 := by
      dsimp only [X,B]
      rw [number_cast]
      simp only [pow_add,pow_one,Nat.cast_pow,Nat.cast_ofNat]
      ring
    have Yeq : (Y:ℤ)=512*(B:ℤ)^2-32*(B:ℤ)-1 := by
      dsimp only [Y,B]
      rw [number_cast]
      simp only [pow_add,pow_one,Nat.cast_pow,Nat.cast_ofNat]
      ring
    have lt32768n : (B-32768)<B := by clear * - big; omega
    have cast32768 : (((B-32768):ℕ):ℤ)=(B:ℤ)-32768 := by exact Nat.cast_sub (R:=ℤ) (by omega)
    have w32768n := complement_weight_equation (a:=(B-32768)) (u:=32768) (t:=n) (by decide) (by change (B-32768)+32768=B;omega)
    have bit32768n : s2 (32768-1)=15 := by decide +kernel
    have lt992n : (B-992)<B := by clear * - big; omega
    have cast992 : (((B-992):ℕ):ℤ)=(B:ℤ)-992 := by exact Nat.cast_sub (R:=ℤ) (by omega)
    have w992n := complement_weight_equation (a:=(B-992)) (u:=992) (t:=n) (by decide) (by change (B-992)+992=B;omega)
    have bit992n : s2 (992-1)=9 := by decide +kernel
    have lt30n : (B-30)<B := by clear * - big; omega
    have cast30 : (((B-30):ℕ):ℤ)=(B:ℤ)-30 := by exact Nat.cast_sub (R:=ℤ) (by omega)
    have w30n := complement_weight_equation (a:=(B-30)) (u:=30) (t:=n) (by decide) (by change (B-30)+30=B;omega)
    have bit30n : s2 (30-1)=4 := by decide +kernel
    have lt0p : 0<B := by clear * - big; omega
    have w0p : s2 0=0 := by decide +kernel
    have lt1p : 1<B := by clear * - big; omega
    have w1p : s2 1=1 := by decide +kernel
    have lt17p : 17<B := by clear * - big; omega
    have w17p : s2 17=2 := by decide +kernel
    have lt64p : 64<B := by clear * - big; omega
    have w64p : s2 64=1 := by decide +kernel
    have lt224p : 224<B := by clear * - big; omega
    have w224p : s2 224=3 := by decide +kernel
    have lt7679p : 7679<B := by clear * - big; omega
    have w7679p : s2 7679=12 := by decide +kernel
    have lt262143p : 262143<B := by clear * - big; omega
    have w262143p : s2 262143=18 := by decide +kernel
    have eq0 : X^2=(1+B*((B-30)+B*224)) := by
      apply (Nat.cast_inj (R:=ℤ)).mp
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Xeq,Yeq,cast30]
      ring
    have sep0 : s2 (X^2)=s2 1+s2 (B-30)+s2 224 := by
      rw [eq0]
      dsimp only [B] at *
      rw [separated_weight lt1p,separated_weight lt30n]
      omega
    have eq1 : X*Y=(1+B*(17+B*((B-992)+B*7679))) := by
      apply (Nat.cast_inj (R:=ℤ)).mp
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Xeq,Yeq,cast992]
      ring
    have sep1 : s2 (X*Y)=s2 1+s2 17+s2 (B-992)+s2 7679 := by
      rw [eq1]
      dsimp only [B] at *
      rw [separated_weight lt1p,separated_weight lt17p,separated_weight lt992n]
      omega
    have eq2 : Y^2=(1+B*(64+B*(0+B*((B-32768)+B*262143)))) := by
      apply (Nat.cast_inj (R:=ℤ)).mp
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Xeq,Yeq,cast32768]
      ring
    have sep2 : s2 (Y^2)=s2 1+s2 64+s2 0+s2 (B-32768)+s2 262143 := by
      rw [eq2]
      dsimp only [B] at *
      rw [separated_weight lt1p,separated_weight lt64p,separated_weight lt0p,separated_weight lt32768n]
      omega
    omega
  · have h : n ≤ 29 := by omega
    interval_cases n <;> decide +kernel
end FourRunFamily
#print axioms FourRunFamily.law2
