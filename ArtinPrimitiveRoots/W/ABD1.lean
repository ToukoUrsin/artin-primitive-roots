/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.W.GAL
import ArtinPrimitiveRoots.W.CHEB
import ArtinPrimitiveRoots.W.ABD1A

/-!
# ABD1: `AnalyticBridgeDensity`

From `SplitThetaAsymp` at `K = ℚ(ζ_k, a^{1/k})` and at `K₁ = ℚ` (where every prime splits),
the elementary squeeze `ABD1.squeeze` gives `splitCount K N · log N / N → 1/n` and
`π'(N) log N / N → 1`; `KummerSplitting` moves from `splitCount` to `kummerCount`
(bounded error); dividing gives `KummerDensity a`.
-/

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace Artin

noncomputable section
open scoped Classical

theorem analyticBridgeDensity : AnalyticBridgeDensity := by
  intro hAsymp hGal hSplit a ha hH k hk
  have hk0 : k ≠ 0 := hk.ne_zero
  have hLN := ABD1.tendsto_log_div_self
  -- the field K
  have : IsGalois ℚ (KummerField a k) := hGal a k
  have hT := hAsymp (KummerField a k) (hH k hk)
  set n : ℝ := (Module.finrank ℚ (KummerField a k) : ℝ) with hn
  have hn0 : n ≠ 0 := by
    rw [hn]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := KummerField a k)).ne'
  have hT' : Tendsto (fun N : ℕ => splitTheta (KummerField a k) N / N) atTop (𝓝 n⁻¹) := by
    have h1 := hT.const_mul n⁻¹
    rw [mul_one] at h1
    refine h1.congr (fun N => ?_)
    rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hS : Tendsto (fun N : ℕ => (splitCount (KummerField a k) N : ℝ) * (Real.log N / N))
      atTop (𝓝 n⁻¹) :=
    ABD1.squeeze (fun p => SplitsCompletely (KummerField a k) p) n⁻¹ hT'
  -- the field K₁ = ℚ: prime counting
  have : IsGalois ℚ (KummerField a 1) := hGal a 1
  have hT1 := hAsymp (KummerField a 1) (hH 1 squarefree_one)
  have hT1' : Tendsto (fun N : ℕ => splitTheta (KummerField a 1) N / N) atTop (𝓝 1) := by
    refine hT1.congr (fun N => ?_)
    rw [kummerField_finrank_one, Nat.cast_one, one_mul]
  have hP0 := ABD1.squeeze (fun p => SplitsCompletely (KummerField a 1) p) 1 hT1'
  have hP : Tendsto (fun N : ℕ => (Nat.primeCounting' N : ℝ) * (Real.log N / N)) atTop (𝓝 1) := by
    refine hP0.congr (fun N => ?_)
    rw [Finset.filter_true_of_mem
      (fun p hp => ABD1.splitsCompletely_one a p (Nat.prime_of_mem_primesBelow hp)),
      Nat.primesBelow_card_eq_primeCounting']
  -- kummerCount vs splitCount
  set m : ℕ := k * a.natAbs with hm
  have hm0 : m ≠ 0 := Nat.mul_ne_zero hk0 (Int.natAbs_ne_zero.mpr ha)
  have hdvd : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ (k : ℤ) * a) → p ∈ m.primeFactors := by
    intro p hp hpd
    rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, hm0⟩
    have := Int.natCast_dvd.mp hpd
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  have hagree : ∀ N : ℕ, ∀ p ∈ N.primesBelow, ¬ (((p : ℕ) : ℤ) ∣ (k : ℤ) * a) →
      ((¬ ((p : ℕ) : ℤ) ∣ a ∧ k ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / k) = 1) ↔
        SplitsCompletely (KummerField a k) p) := by
    intro N p hp hnd
    have hpp := Nat.prime_of_mem_primesBelow hp
    rw [hSplit a k p ha hk0 hpp hnd]
    have hna : ¬ ((p : ℕ) : ℤ) ∣ a := fun h => hnd (dvd_mul_of_dvd_right h _)
    exact ⟨fun h => h.2, fun h => ⟨hna, h⟩⟩
  have hbad : ∀ N : ℕ, #(N.primesBelow.filter (fun p : ℕ => ((p : ℕ) : ℤ) ∣ (k : ℤ) * a)) ≤
      #m.primeFactors := by
    intro N
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hdvd p (Nat.prime_of_mem_primesBelow hp.1) hp.2
  have hDiff : ∀ N : ℕ, |(kummerCount a k N : ℝ) - splitCount (KummerField a k) N| ≤
      (#m.primeFactors : ℝ) := by
    intro N
    have h1 : kummerCount a k N ≤ splitCount (KummerField a k) N +
        #(N.primesBelow.filter (fun p : ℕ => ((p : ℕ) : ℤ) ∣ (k : ℤ) * a)) := by
      unfold kummerCount splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd))
    have h2 : splitCount (KummerField a k) N ≤ kummerCount a k N +
        #(N.primesBelow.filter (fun p : ℕ => ((p : ℕ) : ℤ) ∣ (k : ℤ) * a)) := by
      unfold kummerCount splitCount
      exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree N p hp hnd).symm)
    have h3 := hbad N
    have h1R : (kummerCount a k N : ℝ) ≤ splitCount (KummerField a k) N + #m.primeFactors := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h3 _)
    have h2R : (splitCount (KummerField a k) N : ℝ) ≤ kummerCount a k N + #m.primeFactors := by
      exact_mod_cast h2.trans (Nat.add_le_add_left h3 _)
    rw [abs_sub_le_iff]; constructor <;> linarith
  have hD : Tendsto (fun N : ℕ =>
      ((kummerCount a k N : ℝ) - splitCount (KummerField a k) N) * (Real.log N / N))
      atTop (𝓝 0) := by
    have hB : Tendsto (fun N : ℕ => (#m.primeFactors : ℝ) * (Real.log N / N)) atTop (𝓝 0) := by
      simpa using hLN.const_mul (#m.primeFactors : ℝ)
    refine squeeze_zero_norm (fun N => ?_) hB
    have h0 : 0 ≤ Real.log N / N := div_nonneg (Real.log_natCast_nonneg N) (Nat.cast_nonneg N)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hDiff N) h0
  have hK : Tendsto (fun N : ℕ => (kummerCount a k N : ℝ) * (Real.log N / N)) atTop (𝓝 n⁻¹) := by
    have h1 := hS.add hD
    rw [add_zero] at h1
    refine h1.congr (fun N => ?_)
    ring
  -- divide
  have hQ := hK.div hP one_ne_zero
  rw [div_one] at hQ
  refine hQ.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hne : Real.log N / N ≠ 0 := div_ne_zero (Real.log_pos hN1).ne' (by positivity)
  exact mul_div_mul_right _ _ hne

end

end Artin

#print axioms Artin.analyticBridgeDensity
