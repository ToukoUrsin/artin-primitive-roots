/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.W.SWHOLEA
import ArtinPrimitiveRoots.W.SWHOLEL

/-! SV2, part A: level step and large range for `IndexSieve2` (adapted from W/SWHOLEL, W/SWHOLEG). -/

open Filter Finset Real
open scoped Topology

namespace Artin
namespace SV2

noncomputable section
open scoped Classical

theorem c_nonneg (S : IndexSieve2) : 0 ≤ S.c := by
  have h := (Nat.cast_nonneg _).trans (S.ord 0 0)
  simpa using h

/-- Fixed level: the primes with no prime factor below `y` in `i p` have density `level y`. -/
theorem level_tendsto (S : IndexSieve2) (y : ℕ) :
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | ∀ q ∈ y.primesBelow, ¬ q ∣ S.i p} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (S.level y)) := by
  have hAp : ∀ T ∈ y.primesBelow.powerset, ∀ q ∈ T, q.Prime := fun T hT q hq =>
    (Nat.mem_primesBelow.1 (mem_powerset.1 hT hq)).2
  have h : Tendsto (fun N : ℕ => ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T *
      ((#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ S.i p} : ℝ) / (Nat.primeCounting' N : ℝ))) atTop
      (𝓝 (S.level y)) := by
    rw [IndexSieve2.level]
    exact tendsto_finsetSum _ fun T hT => (S.dens T (hAp T hT)).const_mul _
  refine h.congr fun N => ?_
  have h' : (#{p ∈ N.primesBelow | ∀ q ∈ y.primesBelow, ¬ q ∣ S.i p} : ℝ) =
      ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T * (#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ S.i p} : ℝ) := by
    exact_mod_cast SWHOLE.incl_excl N.primesBelow y.primesBelow S.i
  rw [h', sum_div]
  exact sum_congr rfl fun T _ => by ring

open SWHOLE in
/-- Large range `q > √N log N` via the order bound. -/
theorem large (S : IndexSieve2) : Tendsto (fun N : ℕ =>
    (#{p ∈ N.primesBelow | S.B < p ∧ ∃ q : ℕ, q.Prime ∧ √(N : ℝ) * Real.log N < q ∧
      q ∣ S.i p} : ℝ) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
  have hc := c_nonneg S
  apply tendsto_div_pi'_of_le (K := S.c * 14)
  filter_upwards [eventually_ge_atTop 3] with N hN
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hlN := one_le_log hN
  have hl : 0 < Real.log N := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsp : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNpos
  have hs := Real.mul_self_sqrt hNpos.le
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = √(N : ℝ) / Real.log N := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨z, hz⟩ : ∃ z : ℕ, z = ⌈a⌉₊ := ⟨_, rfl⟩
  have hsub : {p ∈ N.primesBelow | S.B < p ∧ ∃ q : ℕ, q.Prime ∧ √(N : ℝ) * Real.log N < q ∧
      q ∣ S.i p} ⊆ {p ∈ N.primesBelow | S.B < p ∧ p - 1 ≤ z * S.i p} := by
    intro p hp
    rw [mem_filter] at hp ⊢
    obtain ⟨hpN, hB, q, hq, hqY, hqd⟩ := hp
    refine ⟨hpN, hB, ?_⟩
    have hpp := (Nat.mem_primesBelow.1 hpN).2
    have hpN' := (Nat.mem_primesBelow.1 hpN).1
    obtain ⟨m, hm⟩ := S.i_dvd p hpp hB
    have h2 := hpp.two_le
    have hi0 : S.i p ≠ 0 := by
      rintro h
      rw [h, zero_mul] at hm
      omega
    have hqi : q ≤ S.i p := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hqd
    have hiR : √(N : ℝ) * Real.log N < (S.i p : ℝ) := hqY.trans_le (by exact_mod_cast hqi)
    have hmN : (S.i p : ℝ) * m < N := by
      have : S.i p * m < N := by rw [← hm]; omega
      exact_mod_cast this
    have hmR : (m : ℝ) ≤ a := by
      rw [ha, le_div_iff₀ hl]
      by_contra hcon
      push_neg at hcon
      have h1 : (m : ℝ) * (√(N : ℝ) * Real.log N) ≤ m * S.i p :=
        mul_le_mul_of_nonneg_left hiR.le (Nat.cast_nonneg m)
      have h3 : √(N : ℝ) * √(N : ℝ) < m * Real.log N * √(N : ℝ) := mul_lt_mul_of_pos_right hcon hsp
      nlinarith
    have hmz : m ≤ z := by
      have : (m : ℝ) ≤ (z : ℝ) := by rw [hz]; exact hmR.trans (Nat.le_ceil a)
      exact_mod_cast this
    rw [hm, mul_comm]
    exact Nat.mul_le_mul hmz le_rfl
  have hz1 : (z : ℝ) ≤ a + 1 := by rw [hz]; exact (Nat.ceil_lt_add_one ha0).le
  have ha2 : a ^ 2 = (N : ℝ) / Real.log N ^ 2 := by rw [ha, div_pow, Real.sq_sqrt hNpos.le]
  have hone := one_le_div_log_sq (by omega : 2 ≤ N)
  have hz2 : (z : ℝ) ^ 2 + 1 ≤ 14 * ((N : ℝ) / Real.log N ^ 2) := by
    have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
    have h1 := mul_le_mul hz1 hz1 hz0 (by linarith)
    nlinarith [sq_nonneg (a - 1)]
  calc _ ≤ (#{p ∈ N.primesBelow | S.B < p ∧ p - 1 ≤ z * S.i p} : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ S.c * ((z : ℝ) ^ 2 + 1) := S.ord z N
    _ ≤ S.c * (14 * ((N : ℝ) / Real.log N ^ 2)) := mul_le_mul_of_nonneg_left hz2 hc
    _ = S.c * 14 * ((N : ℝ) / Real.log N ^ 2) := by ring

end

end SV2
end Artin
