/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.W.KSIEVE

/-!
# KS2: the index sieve (second form) for a fixed a (KummerSieve2)
-/

open Filter Finset
open scoped Topology

namespace Artin

noncomputable section
open scoped Classical

theorem kummerSieve2 : KummerSieve2 := by
  intro hIL hOB a h s ha hh hKD hSU hw
  obtain ⟨c, hc⟩ := hOB a ha
  obtain ⟨A₀, C₀, N₀, hU⟩ := hSU
  have hx : 2 ≤ a.natAbs := by
    have : (2 : ℤ) ≤ (a.natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact ha
    exact_mod_cast this
  have hndvd : ∀ p : ℕ, a.natAbs < p → ¬ ((p : ℕ) : ℤ) ∣ a := by
    intro p hp hd
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp hd)
    omega
  set m : ℝ := (a.natAbs.primeFactors.card : ℝ) with hm
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hA : ∀ N : ℕ, (#{p ∈ N.primesBelow | ((p : ℕ) : ℤ) ∣ a} : ℝ) ≤ m := by
    intro N
    rw [hm]
    exact_mod_cast Finset.card_le_card (fun p hp => by
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesBelow hp.1,
        Int.natCast_dvd.mp hp.2, by omega⟩)
  refine ⟨{ i := index a, B := a.natAbs, w := fun T => kummerWeight h s (∏ q ∈ T, q),
            u := fun q => kummerWeight h s q, A := A₀, C := C₀ + m, c := c, N₀ := max N₀ 3,
            i_dvd := ?i_dvd, dens := ?dens, single := ?single, u_nonneg := ?u_nonneg,
            summable := ?summable, ord := ?ord }, rfl, rfl⟩
  case i_dvd =>
    exact fun p hp hB => hIL.2.1 a p hp (hndvd p hB)
  case ord =>
    intro z N
    refine le_trans ?_ (hc z N)
    exact_mod_cast Finset.card_le_card (fun p hp => by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hndvd p hp.2.1, hp.2.2⟩)
  case u_nonneg =>
    exact fun q => KSIEVE_kw_nonneg _ _ _
  case summable =>
    have hs : Summable fun q : Nat.Primes => 4 * (h : ℝ) * ((q : ℕ) : ℝ) ^ (-2 : ℝ) :=
      (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun q => KSIEVE_kw_nonneg _ _ _) (fun q => ?_) hs
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
    exact KSIEVE_kw_prime_le h s q q.2 hh
  case dens =>
    intro T hT
    have hsq := KSIEVE_sqfree T hT
    have h1 := hKD _ hsq
    rw [hw _ hsq] at h1
    have hπ : Tendsto (fun N : ℕ => (Nat.primeCounting' N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting'
    have h2 : Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | ((p : ℕ) : ℤ) ∣ a} : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
      have hb : Tendsto (fun N : ℕ => m / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hπ
      refine squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (fun N => div_le_div_of_nonneg_right (hA N) (Nat.cast_nonneg _)) hb
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr (fun N => ?_)
    rw [KSIEVE_count_eq hIL a T hT N, Nat.cast_add, add_div]
  case single =>
    intro N hN q hq
    have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
    have hX := KSIEVE_count_eq hIL a {q} (by simpa using hq) N
    rw [Finset.prod_singleton] at hX
    have hS : #{p ∈ N.primesBelow | ∀ r ∈ ({q} : Finset ℕ), r ∣ index a p} =
        #{p ∈ N.primesBelow | q ∣ index a p} := by simp
    rw [hS] at hX
    have hUq := hU N hN0 q hq
    rw [div_eq_mul_inv, hw q hq.squarefree] at hUq
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hl : 1 ≤ Real.log N := by
      have he := Real.exp_one_lt_d9
      norm_num at he
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hs1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by linarith)
    have hl3 : Real.log N ≤ Real.log N ^ 3 := by
      have h2 : 1 ≤ Real.log N ^ 2 := one_le_pow₀ hl
      calc Real.log N = Real.log N * 1 := (mul_one _).symm
        _ ≤ Real.log N * Real.log N ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = Real.log N ^ 3 := by ring
    have hlog3 : Real.log N ≤ √(N : ℝ) * Real.log N ^ 3 := by nlinarith
    have hAl : (#{p ∈ N.primesBelow | ((p : ℕ) : ℤ) ∣ a} : ℝ) * Real.log N ≤
        m * (√(N : ℝ) * Real.log N ^ 3) :=
      mul_le_mul (hA N) hlog3 (by linarith) hm0
    rw [hX, Nat.cast_add, add_mul]
    linarith

end

end Artin

#print axioms Artin.kummerSieve2
