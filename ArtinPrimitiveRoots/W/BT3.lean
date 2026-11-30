/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.W.BT3B
import ArtinPrimitiveRoots.W.BT3C

/-!
# BT3: WeakBrunTitchmarsh via a self-contained Selberg Lambda^2 sieve
-/

open Finset

namespace Artin

theorem weakBrunTitchmarsh : WeakBrunTitchmarsh := by
  refine ⟨280, 3, fun N hN q hq hqN => ?_⟩
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  set L := Real.log N with hLdef
  -- the sieve level
  have hR1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  set z := ⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ with hzdef
  have hz1 : 1 ≤ z := Nat.le_floor (by exact_mod_cast hR1)
  have hzle : (z : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
  have hzlt : (N : ℝ) ^ (1 / 20 : ℝ) < z + 1 := Nat.lt_floor_add_one _
  have hlogz : L / 20 ≤ Real.log ((z : ℝ) + 1) := by
    have h1 : Real.log ((N : ℝ) ^ (1 / 20 : ℝ)) = 1 / 20 * L := Real.log_rpow hN0 _
    have h2 := Real.log_le_log (by positivity) hzlt.le
    linarith
  have hG := BT3.G_ge_log (z := z) hq.two_le
  have hGL : L / 80 ≤ BT3.G q z := by linarith
  have hGpos : 0 < BT3.G q z := by linarith
  have hsieve := BT3.sieve_bound hq hz1 N
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  set X := (N : ℝ) / q with hX
  have hX0 : 0 ≤ X := by positivity
  have hM : ((N / q : ℕ) : ℝ) ≤ X := Nat.cast_div_le
  have hM0 : (0 : ℝ) ≤ ((N / q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hMG : ((N / q : ℕ) : ℝ) / BT3.G q z ≤ 80 * X / L := by
    rw [div_le_div_iff₀ hGpos (by linarith)]
    have hL0 : 0 ≤ L := by linarith
    calc ((N / q : ℕ) : ℝ) * L ≤ X * L := mul_le_mul_of_nonneg_right hM hL0
      _ ≤ X * (80 * BT3.G q z) := mul_le_mul_of_nonneg_left (by linarith) hX0
      _ = 80 * X * BT3.G q z := by ring
  have hz6 : (z : ℝ) ^ 6 ≤ (N : ℝ) ^ (3 / 10 : ℝ) := by
    calc (z : ℝ) ^ 6 ≤ ((N : ℝ) ^ (1 / 20 : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hzle 6
      _ = (N : ℝ) ^ (3 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
        norm_num
  have hzz : (z : ℝ) ≤ (z : ℝ) ^ 6 := by
    have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    calc (z : ℝ) = (z : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (z : ℝ) ^ 6 := pow_le_pow_right₀ this (by norm_num)
  -- the power of the logarithm
  set L4 := L ^ (1 / 4 : ℝ) with hL4
  have hL4pos : 0 < L4 := Real.rpow_pos_of_pos (by linarith) _
  have hL4le : L4 ≤ L := by
    calc L4 = L ^ (1 / 4 : ℝ) := rfl
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  -- the small terms
  set P := (N : ℝ) ^ (3 / 10 : ℝ) with hP
  set R := (N : ℝ) ^ (1 / 10 : ℝ) with hR
  have hP0 : 0 ≤ P := by positivity
  have hsqrt : Real.sqrt N = P * R ^ 2 := by
    rw [hP, hR, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
      ← Real.rpow_add hN0]
    norm_num
  have hLR : L ≤ 10 * R := by
    have := Real.log_le_rpow_div hN0.le (by norm_num : (0 : ℝ) < 1 / 10)
    calc L ≤ R / (1 / 10) := this
      _ = 10 * R := by ring
  have hXL : Real.sqrt N ≤ X * L := by
    rw [hX, div_mul_eq_mul_div, le_div_iff₀ hq0]
    have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
    have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    calc Real.sqrt N * q ≤ Real.sqrt N * (Real.sqrt N * L) := mul_le_mul_of_nonneg_left hqN hs0
      _ = N * L := by rw [← mul_assoc, hs]
  have hsmall : 2 * P ≤ 200 * X / L4 := by
    rw [le_div_iff₀ hL4pos]
    have hL2 : L ^ 2 ≤ 100 * R ^ 2 := by
      calc L ^ 2 ≤ (10 * R) ^ 2 := pow_le_pow_left₀ (by linarith) hLR 2
        _ = 100 * R ^ 2 := by ring
    have h1 : P * L ^ 2 ≤ 100 * (X * L) := by
      calc P * L ^ 2 ≤ P * (100 * R ^ 2) := mul_le_mul_of_nonneg_left hL2 hP0
        _ = 100 * (P * R ^ 2) := by ring
        _ = 100 * Real.sqrt N := by rw [hsqrt]
        _ ≤ 100 * (X * L) := by linarith
    have h2 : P * L ≤ 100 * X := by
      refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < L)
      calc P * L * L = P * L ^ 2 := by ring
        _ ≤ 100 * (X * L) := h1
        _ = 100 * X * L := by ring
    calc 2 * P * L4 ≤ 2 * P * L := mul_le_mul_of_nonneg_left hL4le (by positivity)
      _ = 2 * (P * L) := by ring
      _ ≤ 200 * X := by linarith
  have hbig : 80 * X / L ≤ 80 * X / L4 :=
    div_le_div_of_nonneg_left (by positivity) hL4pos hL4le
  calc (#{p ∈ N.primesBelow | q ∣ p - 1} : ℝ)
      ≤ z + ((N / q : ℕ) : ℝ) / BT3.G q z + (z : ℝ) ^ 6 := hsieve
    _ ≤ 80 * X / L4 + 200 * X / L4 := by linarith
    _ = 280 * X / L4 := by ring
    _ = 280 * N / (q * L4) := by rw [hX, ← mul_div_assoc, div_div]

#print axioms Artin.weakBrunTitchmarsh

end Artin
