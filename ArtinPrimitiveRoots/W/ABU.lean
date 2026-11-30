/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces2

/-!
# ABU: the analytic bridge, upper bound (route B)

`Artin.analyticBridgeUpper : AnalyticBridgeUpper`.
-/

open Filter Finset Polynomial NumberField
open ArtinPrimitiveRootsConjecture

namespace Artin

noncomputable section
open scoped Classical

/-- The real-arithmetic core of the bridge. -/
lemma ABU.arith (A C A' C' la n T D L s N K sm : ℝ) (hA : A ≤ A') (hC : C ≤ C') (hC' : 0 ≤ C')
    (hla : 0 ≤ la) (hn : 0 < n) (hL : 1 ≤ L) (hs : 0 ≤ s) (hD : 0 ≤ D)
    (hDn : D ≤ n * (2 * L + la)) (hU : n * T ≤ A * N + C * s * L ^ 2 * (D + n))
    (hK : K * L ≤ 2 * T + sm * L) (hsm : sm ≤ s) (hN : 0 ≤ N) :
    K * L ≤ 2 * A' * N / n + (1 + 2 * C' * (3 + la)) * s * L ^ 3 := by
  have hX : 0 ≤ s * L ^ 2 := mul_nonneg hs (pow_nonneg (by linarith) 2)
  have h1 : n * (1 + la) * 1 ≤ n * (1 + la) * L :=
    mul_le_mul_of_nonneg_left hL (mul_nonneg hn.le (by linarith))
  have hDn' : D + n ≤ n * ((3 + la) * L) := by nlinarith
  have h2 : C * (s * L ^ 2) * (D + n) ≤ C' * (s * L ^ 2) * (D + n) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hX) (by linarith)
  have h3 : C' * (s * L ^ 2) * (D + n) ≤ C' * (s * L ^ 2) * (n * ((3 + la) * L)) :=
    mul_le_mul_of_nonneg_left hDn' (mul_nonneg hC' hX)
  have h4 : A * N ≤ A' * N := mul_le_mul_of_nonneg_right hA hN
  have hU' : n * T ≤ A' * N + n * (C' * (3 + la) * s * L ^ 3) := by
    have e1 : C * s * L ^ 2 * (D + n) = C * (s * L ^ 2) * (D + n) := by ring
    have e2 : C' * (s * L ^ 2) * (n * ((3 + la) * L)) = n * (C' * (3 + la) * s * L ^ 3) := by ring
    rw [e1] at hU
    linarith
  have hT : T ≤ A' * N / n + C' * (3 + la) * s * L ^ 3 := by
    have e : n * (A' * N / n + C' * (3 + la) * s * L ^ 3) =
        A' * N + n * (C' * (3 + la) * s * L ^ 3) := by
      rw [mul_add, mul_div_assoc', mul_comm n (A' * N), mul_div_assoc, div_self hn.ne', mul_one]
    exact le_of_mul_le_mul_left (by rw [e]; exact hU') hn
  have h5 : sm * L ≤ s * L := mul_le_mul_of_nonneg_right hsm (by linarith)
  have h6 : s * L ≤ s * L ^ 3 := mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by norm_num)) hs
  have e3 : 2 * A' * N / n = 2 * (A' * N / n) := by ring
  have e4 : (1 + 2 * C' * (3 + la)) * s * L ^ 3 =
      s * L ^ 3 + 2 * (C' * (3 + la) * s * L ^ 3) := by ring
  rw [e3, e4]
  linarith

theorem analyticBridgeUpper : AnalyticBridgeUpper := by
  intro hTh hSplit hDisc a ha hH
  obtain ⟨A, C, N₀, hU⟩ := hTh
  have hla0 : 0 ≤ Real.log (a.natAbs : ℝ) := Real.log_natCast_nonneg _
  refine ⟨2 * max A 0, 1 + 2 * max C 0 * (3 + Real.log (a.natAbs : ℝ)), max N₀ 8, ?_⟩
  intro N hN q hq
  have hN0 : N₀ ≤ N := le_of_max_le_left hN
  have hN8 : 8 ≤ N := le_of_max_le_right hN
  have hRH : DedekindZetaRH (KummerField a q) := hH q hq.squarefree
  have hn0 : (0 : ℝ) < (Module.finrank ℚ (KummerField a q) : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ (KummerField a q))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 1 ≤ Real.log N := by
    have h8 : Real.log 8 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN8)
    have h83 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  by_cases hk : kummerCount a q N = 0
  · rw [hk, Nat.cast_zero, zero_mul]
    have h1 : 0 ≤ 2 * max A 0 * (N : ℝ) / (Module.finrank ℚ (KummerField a q) : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hNpos.le) hn0.le
    have h2 : 0 ≤ 1 + 2 * max C 0 * (3 + Real.log (a.natAbs : ℝ)) := by
      have := mul_nonneg (le_max_right C 0) (by linarith : (0:ℝ) ≤ 3 + Real.log (a.natAbs : ℝ))
      linarith
    have h3 : 0 ≤ √(N : ℝ) * Real.log N ^ 3 :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) 3)
    have h4 := mul_nonneg h2 h3
    rw [← mul_assoc] at h4
    linarith
  -- the set counted by kummerCount
  have hmemS : ∀ p, p ∈ ({p ∈ N.primesBelow | ¬ ((p : ℕ) : ℤ) ∣ a ∧ q ∣ p - 1 ∧
      (a : ZMod p) ^ ((p - 1) / q) = 1} : Finset ℕ) →
      p.Prime ∧ p < N ∧ ¬ ((p : ℕ) : ℤ) ∣ a ∧ q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact ⟨Nat.prime_of_mem_primesBelow hp.1, Nat.lt_of_mem_primesBelow hp.1, hp.2⟩
  have hqlt : ∀ p : ℕ, p.Prime → q ∣ p - 1 → q < p := by
    intro p hp hd
    have h1 : 0 < p - 1 := by have := hp.two_le; omega
    have := Nat.le_of_dvd h1 hd
    omega
  obtain ⟨p0, hp0⟩ := Finset.card_ne_zero.mp hk
  have hqN : q < N := by
    obtain ⟨hpp, hpN, -, hqd, -⟩ := hmemS p0 hp0
    exact (hqlt p0 hpp hqd).trans hpN
  have hsplitS : ∀ p ∈ ({p ∈ N.primesBelow | ¬ ((p : ℕ) : ℤ) ∣ a ∧ q ∣ p - 1 ∧
      (a : ZMod p) ^ ((p - 1) / q) = 1} : Finset ℕ), SplitsCompletely (KummerField a q) p := by
    intro p hp
    obtain ⟨hpp, -, hpa, hqd, hpow⟩ := hmemS p hp
    have hqp := hqlt p hpp hqd
    have hnd : ¬ (p : ℤ) ∣ (q : ℤ) * a := by
      intro h
      rcases (Nat.prime_iff_prime_int.mp hpp).dvd_or_dvd h with h1 | h1
      · have h2 : p ∣ q := Int.natCast_dvd_natCast.mp h1
        have := (Nat.prime_dvd_prime_iff_eq hpp hq).mp h2
        omega
      · exact hpa h1
    exact (hSplit a q p ha hq.ne_zero hpp hnd).mpr ⟨hqd, hpow⟩
  have hsum1 : ∑ p ∈ ({p ∈ N.primesBelow | ¬ ((p : ℕ) : ℤ) ∣ a ∧ q ∣ p - 1 ∧
      (a : ZMod p) ^ ((p - 1) / q) = 1} : Finset ℕ), Real.log p ≤
      splitTheta (KummerField a q) N := by
    unfold splitTheta
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp hp).1, hsplitS p hp⟩
    · intro p _ _; exact Real.log_natCast_nonneg p
  have hpt : ∀ p ∈ ({p ∈ N.primesBelow | ¬ ((p : ℕ) : ℤ) ∣ a ∧ q ∣ p - 1 ∧
      (a : ZMod p) ^ ((p - 1) / q) = 1} : Finset ℕ),
      Real.log N ≤ 2 * Real.log p + (if p * p < N then Real.log N else 0) := by
    intro p hp
    split_ifs with h
    · have := Real.log_natCast_nonneg p; linarith
    · push Not at h
      have hp0 : (0:ℝ) < p := by exact_mod_cast (hmemS p hp).1.pos
      have h' : Real.log N ≤ Real.log ((p:ℝ) * p) :=
        Real.log_le_log hNpos (by exact_mod_cast h)
      rw [Real.log_mul hp0.ne' hp0.ne'] at h'
      linarith
  have hsum2 := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum2
  have hsm : #(({p ∈ N.primesBelow | ¬ ((p : ℕ) : ℤ) ∣ a ∧ q ∣ p - 1 ∧
      (a : ZMod p) ^ ((p - 1) / q) = 1} : Finset ℕ).filter (fun p => p * p < N)) ≤ Nat.sqrt N := by
    calc _ ≤ #(Finset.Ioc 0 (Nat.sqrt N)) := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_Ioc]
          exact ⟨(hmemS p hp.1).1.pos, Nat.le_sqrt.mpr hp.2.le⟩
      _ = Nat.sqrt N := by simp
  have hsm' : (#(({p ∈ N.primesBelow | ¬ ((p : ℕ) : ℤ) ∣ a ∧ q ∣ p - 1 ∧
      (a : ZMod p) ^ ((p - 1) / q) = 1} : Finset ℕ).filter (fun p => p * p < N)) : ℝ) ≤ √(N : ℝ) :=
    le_trans (by exact_mod_cast hsm) Real.nat_sqrt_le_real_sqrt
  -- discriminant
  have hlogq : Real.log q ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hqN.le)
  have hdisc : Real.log ((NumberField.discr (KummerField a q)).natAbs : ℝ) ≤
      (Module.finrank ℚ (KummerField a q) : ℝ) * (2 * Real.log N + Real.log (a.natAbs : ℝ)) := by
    have hd := hDisc a q ha hq
    have hpos : 0 < (NumberField.discr (KummerField a q)).natAbs :=
      Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)
    have hd' : ((NumberField.discr (KummerField a q)).natAbs : ℝ) ≤
        ((q : ℝ) ^ 2 * (a.natAbs : ℝ)) ^ Module.finrank ℚ (KummerField a q) := by
      exact_mod_cast hd
    have hq2 : ((q : ℝ) ^ 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
    have ha2 : (a.natAbs : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr ha
    have h1 := Real.log_le_log (by exact_mod_cast hpos) hd'
    rw [Real.log_pow, Real.log_mul hq2 ha2, Real.log_pow] at h1
    have h2 : (Module.finrank ℚ (KummerField a q) : ℝ) *
        (((2 : ℕ) : ℝ) * Real.log q + Real.log (a.natAbs : ℝ)) ≤
        (Module.finrank ℚ (KummerField a q) : ℝ) * (2 * Real.log N + Real.log (a.natAbs : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hn0.le
      push_cast
      linarith
    exact h1.trans h2
  have hU1 := hU (KummerField a q) hRH N hN0
  exact ABU.arith A C (max A 0) (max C 0) (Real.log (a.natAbs : ℝ))
    (Module.finrank ℚ (KummerField a q) : ℝ) (splitTheta (KummerField a q) N)
    (Real.log ((NumberField.discr (KummerField a q)).natAbs : ℝ)) (Real.log N) (√(N : ℝ)) N
    (kummerCount a q N : ℝ) _
    (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) hla0 hn0 hlogN (Real.sqrt_nonneg _)
    (Real.log_natCast_nonneg _) hdisc hU1 (by unfold kummerCount; linarith) hsm' hNpos.le

end

end Artin

#print axioms Artin.analyticBridgeUpper
