/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

/-! SWHOLE, part A: analytic helper lemmas (Chebyshev lower bound for pi', crude log bounds). -/

open Filter Finset Real
open scoped Topology

namespace Artin
namespace SWHOLE

noncomputable section
open scoped Classical

/-- Chebyshev lower bound: pi'(N) >= (log 2 / 2) N / log N for N >= 5. -/
theorem pi'_ge {N : ℕ} (hN : 5 ≤ N) :
    (N : ℝ) * (Real.log 2 / 2) / Real.log N ≤ (Nat.primeCounting' N : ℝ) := by
  have h1 := Chebyshev.pi_ge_of_four_le (n := N - 1) (by omega)
  rw [Nat.primeCounting_sub_one, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h1
  have hNr : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hl1 : 0 < Real.log ((N : ℝ) - 1) := Real.log_pos (by linarith)
  have hl0 : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hl2 : Real.log ((N : ℝ) - 1) ≤ Real.log N := Real.log_le_log (by linarith) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_trans ?_ h1
  rw [div_le_div_iff₀ hl0 hl1]
  have h3 : (N : ℝ) * (Real.log 2 / 2) ≤ ((N : ℝ) - 1) * Real.log 2 := by nlinarith
  calc (N : ℝ) * (Real.log 2 / 2) * Real.log ((N : ℝ) - 1)
      ≤ ((N : ℝ) - 1) * Real.log 2 * Real.log ((N : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right h3 hl1.le
    _ ≤ ((N : ℝ) - 1) * Real.log 2 * Real.log N := by
        apply mul_le_mul_of_nonneg_left hl2
        have : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
        positivity

theorem pi'_pos {N : ℕ} (hN : 5 ≤ N) : 0 < (Nat.primeCounting' N : ℝ) := by
  have hNr : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hl0 : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact lt_of_lt_of_le (by positivity) (pi'_ge hN)

/-- If |g N| <= K N / log^2 N eventually then g N / pi'(N) tends to 0. -/
theorem tendsto_div_pi'_of_le {g : ℕ → ℝ} {K : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, |g N| ≤ K * ((N : ℝ) / Real.log N ^ 2)) :
    Tendsto (fun N : ℕ => g N / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (2 * |K| / Real.log 2) * (Real.log N)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hlog).const_mul (2 * |K| / Real.log 2)
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [h, eventually_ge_atTop 5] with N hN h5
  have hNr : (5 : ℝ) ≤ N := by exact_mod_cast h5
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi := pi'_ge h5
  have hpos : 0 < (N : ℝ) * (Real.log 2 / 2) / Real.log N := by positivity
  have hpp : 0 < (Nat.primeCounting' N : ℝ) := hpos.trans_le hpi
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpp, div_le_iff₀ hpp]
  calc |g N| ≤ K * ((N : ℝ) / Real.log N ^ 2) := hN
    _ ≤ |K| * ((N : ℝ) / Real.log N ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ = (2 * |K| / Real.log 2) * (Real.log N)⁻¹ * ((N : ℝ) * (Real.log 2 / 2) / Real.log N) := by
        field_simp
    _ ≤ (2 * |K| / Real.log 2) * (Real.log N)⁻¹ * (Nat.primeCounting' N : ℝ) :=
        mul_le_mul_of_nonneg_left hpi (by positivity)

/-- If |f N - a pi'(N)| <= K N / log^2 N eventually then f N / pi'(N) tends to a. -/
theorem tendsto_of_err {f : ℕ → ℝ} {a K : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, |f N - a * (Nat.primeCounting' N : ℝ)| ≤ K * ((N : ℝ) / Real.log N ^ 2)) :
    Tendsto (fun N : ℕ => f N / (Nat.primeCounting' N : ℝ)) atTop (𝓝 a) := by
  have h1 := (tendsto_div_pi'_of_le h).add_const a
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with N h5
  have hpp := pi'_pos h5
  rw [sub_div, mul_div_cancel_right₀ _ hpp.ne', sub_add_cancel]

theorem one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith

/-- sqrt N log^2 N <= 4096 N / log^2 N. -/
theorem sqrt_mul_log_sq_le (N : ℕ) :
    √(N : ℝ) * Real.log N ^ 2 ≤ 4096 * ((N : ℝ) / Real.log N ^ 2) := by
  rcases Nat.lt_or_ge N 2 with h | h
  · interval_cases N <;> simp
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast h
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have h8 : Real.log N ≤ (N : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hr : ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 4 = √(N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h4 : Real.log N ^ 4 ≤ 4096 * √(N : ℝ) := by
    rw [← hr]
    calc Real.log N ^ 4 ≤ ((N : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8)) ^ 4 := by gcongr
      _ = 4096 * ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 4 := by ring
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg (N : ℝ))
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  calc √(N : ℝ) * Real.log N ^ 2 * Real.log N ^ 2 = √(N : ℝ) * Real.log N ^ 4 := by ring
    _ ≤ √(N : ℝ) * (4096 * √(N : ℝ)) := h5
    _ = 4096 * N := by linear_combination 4096 * hs

/-- sqrt N log N <= 4096 N / log^2 N for N >= 3. -/
theorem sqrt_mul_log_le {N : ℕ} (hN : 3 ≤ N) :
    √(N : ℝ) * Real.log N ≤ 4096 * ((N : ℝ) / Real.log N ^ 2) := by
  have h1 := one_le_log hN
  refine le_trans ?_ (sqrt_mul_log_sq_le N)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  nlinarith

/-- 1 <= 4 N / log^2 N for N >= 2. -/
theorem one_le_div_log_sq {N : ℕ} (hN : 2 ≤ N) : 1 ≤ 4 * ((N : ℝ) / Real.log N ^ 2) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have h2 : Real.log N ≤ (N : ℝ) ^ ((1 : ℝ) / 2) / (1 / 2) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h2
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  have hs := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  calc Real.log N ^ 2 ≤ (√(N : ℝ) / (1 / 2)) ^ 2 := by gcongr
    _ = 4 * (N : ℝ) := by linear_combination 4 * hs

theorem C_nonneg (S : IndexSieve) : 0 ≤ S.C := by
  have h := (abs_nonneg _).trans (S.count ∅ (by simp) 2 le_rfl)
  simp only [sum_empty, add_zero] at h
  have hp : 0 < √((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.log_pos (by norm_num))
  by_contra hc
  push_neg at hc
  have : S.C * √((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) < 0 := by
    rw [mul_assoc]; exact mul_neg_of_neg_of_pos hc hp
  linarith

theorem c_nonneg (S : IndexSieve) : 0 ≤ S.c := by
  have h := (Nat.cast_nonneg _).trans (S.ord 0 0)
  simpa using h

theorem card_union5_le {α : Type*} [DecidableEq α] (a b c d e : Finset α) :
    #(a ∪ b ∪ c ∪ d ∪ e) ≤ #a + #b + #c + #d + #e := by
  have h1 := card_union_le (a ∪ b ∪ c ∪ d) e
  have h2 := card_union_le (a ∪ b ∪ c) d
  have h3 := card_union_le (a ∪ b) c
  have h4 := card_union_le a b
  omega

end

end SWHOLE
end Artin
