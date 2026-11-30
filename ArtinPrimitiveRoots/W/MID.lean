/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

/-!
# Hooley's middle range from weak Brun–Titchmarsh

Union bound over primes q in the window (√N / log³ N, √N log N], weak Brun–Titchmarsh for each
progression 1 mod q, the window bound on ∑ 1/q, and Chebyshev's lower bound for π'(N).
-/

open Filter Finset
open scoped Topology

namespace Artin

open scoped Classical

/-- Union bound: a prime p < N with a prime factor q of p - 1 in (a, b] is counted in the
progression 1 mod q, and q ≤ p - 1 < N. -/
lemma mid_card_le (N : ℕ) (a b : ℝ) :
    (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ a < q ∧ (q : ℝ) ≤ b ∧ q ∣ p - 1} : ℝ) ≤
      ∑ q ∈ {q ∈ N.primesBelow | a < ((q : ℕ) : ℝ) ∧ ((q : ℕ) : ℝ) ≤ b},
        (#{p ∈ N.primesBelow | q ∣ p - 1} : ℝ) := by
  have h : {p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ a < q ∧ (q : ℝ) ≤ b ∧ q ∣ p - 1} ⊆
      ({q ∈ N.primesBelow | a < ((q : ℕ) : ℝ) ∧ ((q : ℕ) : ℝ) ≤ b}).biUnion
        (fun q => {p ∈ N.primesBelow | q ∣ p - 1}) := by
    intro p hp
    simp only [mem_filter, Nat.mem_primesBelow] at hp
    obtain ⟨⟨hpN, hp⟩, q, hq, haq, hqb, hqp⟩ := hp
    have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
    have hqle : q ≤ p - 1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hp1) hqp
    simp only [mem_biUnion, mem_filter, Nat.mem_primesBelow]
    exact ⟨q, ⟨⟨by omega, hq⟩, haq, hqb⟩, ⟨hpN, hp⟩, hqp⟩
  have := (card_le_card h).trans card_biUnion_le
  exact_mod_cast this

/-- The final real-number manipulation. -/
lemma mid_arith {A S P N L L4 LL Cp Cq : ℝ} (hA : 0 ≤ A) (hCp : 0 ≤ Cp)
    (hN : 0 < N) (hL : 0 < L) (hL4 : 0 < L4)
    (h1 : A ≤ Cp * N / L4 * S) (h2 : S ≤ Cq * LL / L) (h3 : Real.log 2 / 2 * N / L ≤ P) :
    A / P ≤ 2 * Cp * Cq / Real.log 2 * (LL / L4) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlow : 0 < Real.log 2 / 2 * N / L := by positivity
  have h1' : A ≤ Cp * N / L4 * (Cq * LL / L) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hN' := hN.ne'
  have hL' := hL.ne'
  have hL4' := hL4.ne'
  have hl2' := hl2.ne'
  calc A / P ≤ A / (Real.log 2 / 2 * N / L) := div_le_div_of_nonneg_left hA hlow h3
    _ ≤ Cp * N / L4 * (Cq * LL / L) / (Real.log 2 / 2 * N / L) :=
        div_le_div_of_nonneg_right h1' hlow.le
    _ = 2 * Cp * Cq / Real.log 2 * (LL / L4) := by field_simp

/-- Chebyshev lower bound in the form π'(N) ≥ (log 2 / 2) N / log N for N ≥ 5. -/
lemma mid_pi_lower (N : ℕ) (hN5 : 5 ≤ N) :
    Real.log 2 / 2 * N / Real.log N ≤ (Nat.primeCounting' N : ℝ) := by
  have hN : (5 : ℝ) ≤ N := by exact_mod_cast hN5
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM : ((N - 1 : ℕ) : ℝ) = N - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hMpos : 1 < (N : ℝ) - 1 := by linarith
  have hlogM : 0 < Real.log ((N : ℝ) - 1) := Real.log_pos hMpos
  have hlogMle : Real.log ((N : ℝ) - 1) ≤ Real.log N := Real.log_le_log (by linarith) (by linarith)
  have h2 := Chebyshev.pi_ge_of_four_le (n := N - 1) (by omega)
  rw [hM, Nat.primeCounting_sub_one] at h2
  have hhalf : (N : ℝ) / 2 ≤ N - 1 := by linarith
  have hh := mul_le_mul_of_nonneg_left hhalf hl2.le
  calc Real.log 2 / 2 * N / Real.log N ≤ ((N : ℝ) - 1) * Real.log 2 / Real.log N := by
        apply div_le_div_of_nonneg_right _ hLpos.le
        nlinarith
    _ ≤ ((N : ℝ) - 1) * Real.log 2 / Real.log ((N : ℝ) - 1) :=
        div_le_div_of_nonneg_left (mul_pos (by linarith) hl2).le hlogM hlogMle
    _ ≤ _ := h2

theorem middleFromBT : MiddleFromBT := by
  unfold MiddleFromBT MiddleRangeSmall WeakBrunTitchmarsh PrimeRecipWindow
  rintro ⟨C, N₀, hC⟩ ⟨C', N₁, hC'⟩
  have hbound : ∀ᶠ N : ℕ in atTop,
      (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ √(N : ℝ) / Real.log N ^ 3 < q ∧
        (q : ℝ) ≤ √(N : ℝ) * Real.log N ∧ q ∣ p - 1} : ℝ) / (Nat.primeCounting' N : ℝ) ≤
        2 * max C 0 * max C' 0 / Real.log 2 *
          (Real.log (Real.log N) / Real.log N ^ (1 / 4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop N₁, eventually_ge_atTop 5]
      with N hN₀ hN₁ hN5
    have hN : (5 : ℝ) ≤ N := by exact_mod_cast hN5
    have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
    have hL1 : 1 ≤ Real.log N := by
      have h := Real.exp_one_lt_d9
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hLL : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hL1
    have hL4 : 0 < Real.log N ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hA1 : (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ √(N : ℝ) / Real.log N ^ 3 < q ∧
        (q : ℝ) ≤ √(N : ℝ) * Real.log N ∧ q ∣ p - 1} : ℝ) ≤
        max C 0 * N / Real.log N ^ (1 / 4 : ℝ) *
          ∑ q ∈ {q ∈ N.primesBelow | √(N : ℝ) / Real.log N ^ 3 < ((q : ℕ) : ℝ) ∧
            ((q : ℕ) : ℝ) ≤ √(N : ℝ) * Real.log N}, (1 / (q : ℝ)) := by
      refine (mid_card_le N _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      simp only [mem_filter] at hq
      have hqp := Nat.prime_of_mem_primesBelow hq.1
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      refine (hC N hN₀ q hqp hq.2.2).trans ?_
      rw [div_mul_div_comm, mul_one, mul_comm (Real.log (N : ℝ) ^ (1 / 4 : ℝ))]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) (mul_pos hq0 hL4).le
    have hS := (hC' N hN₁).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C' 0) hLL) hLpos.le)
    exact mid_arith (Nat.cast_nonneg _) (le_max_right _ _) (by linarith) hLpos
      hL4 hA1 hS (mid_pi_lower N hN5)
  have hlim : Tendsto (fun N : ℕ => 2 * max C 0 * max C' 0 / Real.log 2 *
      (Real.log (Real.log N) / Real.log N ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have := (h1.comp h2).const_mul (2 * max C 0 * max C' 0 / Real.log 2)
    rw [mul_zero] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbound

end Artin

#print axioms Artin.middleFromBT
