import TwoRunMaximum
import A261593WeightBounds
namespace FourRunFamily
open TwoRuns A261593Weight OMA.S_oeis_a261593
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000 in
theorem law1 (n : ℕ) (hn : 7 ≤ n) :
    let X := number n 4 1
    let Y := number (n+7) (n+5) 1
    s2 (X^2)+s2 (X*Y)+s2 (Y^2)=3*n+16 := by
  dsimp only
  by_cases large : 30 ≤ n
  · let B := (2:ℕ)^n
    let X := number n 4 1
    let Y := number (n+7) (n+5) 1
    change s2 (X^2)+s2 (X*Y)+s2 (Y^2)=_
    have big : 1073741824 ≤ B := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) large
    have Xeq : (X:ℤ)=31*(B:ℤ)-1 := by
      dsimp only [X,B]
      rw [number_cast]
      simp only [pow_add,pow_one,Nat.cast_pow,Nat.cast_ofNat]
      ring
    have Yeq : (Y:ℤ)=8192*(B:ℤ)^2-128*(B:ℤ)-1 := by
      dsimp only [Y,B]
      rw [number_cast]
      simp only [pow_add,pow_one,Nat.cast_pow,Nat.cast_ofNat]
      ring
    have lt2097152n : (B-2097152)<B := by clear * - big; omega
    have cast2097152 : (((B-2097152):ℕ):ℤ)=(B:ℤ)-2097152 := by exact Nat.cast_sub (R:=ℤ) (by omega)
    have w2097152n := complement_weight_equation (a:=(B-2097152)) (u:=2097152) (t:=n) (by decide) (by change (B-2097152)+2097152=B;omega)
    have bit2097152n : s2 (2097152-1)=21 := by decide +kernel
    have lt12160n : (B-12160)<B := by clear * - big; omega
    have cast12160 : (((B-12160):ℕ):ℤ)=(B:ℤ)-12160 := by exact Nat.cast_sub (R:=ℤ) (by omega)
    have w12160n := complement_weight_equation (a:=(B-12160)) (u:=12160) (t:=n) (by decide) (by change (B-12160)+12160=B;omega)
    have bit12160n : s2 (12160-1)=12 := by decide +kernel
    have lt62n : (B-62)<B := by clear * - big; omega
    have cast62 : (((B-62):ℕ):ℤ)=(B:ℤ)-62 := by exact Nat.cast_sub (R:=ℤ) (by omega)
    have w62n := complement_weight_equation (a:=(B-62)) (u:=62) (t:=n) (by decide) (by change (B-62)+62=B;omega)
    have bit62n : s2 (62-1)=5 := by decide +kernel
    have lt0p : 0<B := by clear * - big; omega
    have w0p : s2 0=0 := by decide +kernel
    have lt1p : 1<B := by clear * - big; omega
    have w1p : s2 1=1 := by decide +kernel
    have lt97p : 97<B := by clear * - big; omega
    have w97p : s2 97=3 := by decide +kernel
    have lt256p : 256<B := by clear * - big; omega
    have w256p : s2 256=1 := by decide +kernel
    have lt960p : 960<B := by clear * - big; omega
    have w960p : s2 960=4 := by decide +kernel
    have lt253951p : 253951<B := by clear * - big; omega
    have w253951p : s2 253951=17 := by decide +kernel
    have lt67108863p : 67108863<B := by clear * - big; omega
    have w67108863p : s2 67108863=26 := by decide +kernel
    have eq0 : X^2=(1+B*((B-62)+B*960)) := by
      apply (Nat.cast_inj (R:=ℤ)).mp
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Xeq,Yeq,cast62]
      ring
    have sep0 : s2 (X^2)=s2 1+s2 (B-62)+s2 960 := by
      rw [eq0]
      dsimp only [B] at *
      rw [separated_weight lt1p,separated_weight lt62n]
      omega
    have eq1 : X*Y=(1+B*(97+B*((B-12160)+B*253951))) := by
      apply (Nat.cast_inj (R:=ℤ)).mp
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Xeq,Yeq,cast12160]
      ring
    have sep1 : s2 (X*Y)=s2 1+s2 97+s2 (B-12160)+s2 253951 := by
      rw [eq1]
      dsimp only [B] at *
      rw [separated_weight lt1p,separated_weight lt97p,separated_weight lt12160n]
      omega
    have eq2 : Y^2=(1+B*(256+B*(0+B*((B-2097152)+B*67108863)))) := by
      apply (Nat.cast_inj (R:=ℤ)).mp
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Xeq,Yeq,cast2097152]
      ring
    have sep2 : s2 (Y^2)=s2 1+s2 256+s2 0+s2 (B-2097152)+s2 67108863 := by
      rw [eq2]
      dsimp only [B] at *
      rw [separated_weight lt1p,separated_weight lt256p,separated_weight lt0p,separated_weight lt2097152n]
      omega
    omega
  · have h : n ≤ 29 := by omega
    interval_cases n <;> decide +kernel
end FourRunFamily
#print axioms FourRunFamily.law1
