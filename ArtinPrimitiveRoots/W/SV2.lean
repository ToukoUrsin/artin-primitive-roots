/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.W.SWHOLEA
import ArtinPrimitiveRoots.W.SV2A
import ArtinPrimitiveRoots.W.SV2S

/-! SV2: Hooley's sieve for `IndexSieve2` (`SieveDensity2`), adapted from W/SWHOLE. -/

open Filter Finset Real
open scoped Topology

namespace Artin

noncomputable section
open scoped Classical

open SWHOLE SV2 in
/-- Hooley's sieve, second form, assuming only the middle range estimate. -/
theorem sieveDensity2 : SieveDensity2 := by
  unfold SieveDensity2
  intro S hMR
  have hg : ∀ y : ℕ, Tendsto (fun N : ℕ =>
      (#{p ∈ N.primesBelow | ∀ q ∈ y.primesBelow, ¬ q ∣ S.i p} : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 (S.level y)) := fun y => level_tendsto S y
  have hanti : Antitone S.level := by
    intro y y' hyy'
    refine le_of_tendsto_of_tendsto' (hg y') (hg y) fun N => ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast card_le_card (fun p hp => by
      rw [mem_filter] at hp ⊢
      exact ⟨hp.1, fun q hq => hp.2 q (Nat.mem_primesBelow.2
        ⟨lt_of_lt_of_le (Nat.mem_primesBelow.1 hq).1 hyy', (Nat.mem_primesBelow.1 hq).2⟩)⟩)
  have hnn : ∀ y, 0 ≤ S.level y := fun y => ge_of_tendsto' (hg y) fun N => by positivity
  have hbdd : BddBelow (Set.range S.level) := ⟨0, by rintro _ ⟨y, rfl⟩; exact hnn y⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  refine ⟨⨅ y, S.level y, hlim, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ⨅ y, S.level y := ⟨_, rfl⟩
  rw [← hD] at hlim ⊢
  have hDle : ∀ y, D ≤ S.level y := fun y => hD ▸ ciInf_le hbdd y
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y₁, hy₁⟩ := (Filter.Tendsto.eventually_lt_const (show D < D + ε / 2 by linarith) hlim).exists
  obtain ⟨y₀, hsmall⟩ := small S (ε / 5) (by linarith)
  have hBc : Tendsto (fun N : ℕ => ((S.B : ℝ) + 1) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
    apply tendsto_div_pi'_of_le (K := ((S.B : ℝ) + 1) * 4)
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [abs_of_nonneg (by positivity), mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_div_log_sq hN)
  have e1 : ∀ᶠ N : ℕ in atTop,
      (#{p ∈ N.primesBelow | ∀ q ∈ y₁.primesBelow, ¬ q ∣ S.i p} : ℝ) /
        (Nat.primeCounting' N : ℝ) < D + ε :=
    Filter.Tendsto.eventually_lt_const (by linarith) (hg y₁)
  have e2 : ∀ᶠ N : ℕ in atTop, D - ε / 5 <
      (#{p ∈ N.primesBelow | ∀ q ∈ y₀.primesBelow, ¬ q ∣ S.i p} : ℝ) /
        (Nat.primeCounting' N : ℝ) :=
    Filter.Tendsto.eventually_const_lt (by linarith [hDle y₀]) (hg y₀)
  have e3 : ∀ᶠ N : ℕ in atTop,
      (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ √(N : ℝ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ √(N : ℝ) * Real.log N ∧ q ∣ p - 1} : ℝ) / (Nat.primeCounting' N : ℝ) < ε / 5 :=
    Filter.Tendsto.eventually_lt_const (by linarith) hMR
  have e4 : ∀ᶠ N : ℕ in atTop,
      (#{p ∈ N.primesBelow | S.B < p ∧ ∃ q : ℕ, q.Prime ∧ √(N : ℝ) * Real.log N < q ∧
        q ∣ S.i p} : ℝ) / (Nat.primeCounting' N : ℝ) < ε / 5 :=
    Filter.Tendsto.eventually_lt_const (by linarith) (large S)
  have e5 : ∀ᶠ N : ℕ in atTop, ((S.B : ℝ) + 1) / (Nat.primeCounting' N : ℝ) < ε / 5 :=
    Filter.Tendsto.eventually_lt_const (by linarith) hBc
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (e1.and (e2.and (e3.and (e4.and (e5.and (hsmall.and (eventually_ge_atTop 5)))))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hN₀ N hN
  have hpp := pi'_pos h7
  rw [div_lt_iff₀ hpp] at h1 h3 h4 h5 h6
  rw [lt_div_iff₀ hpp] at h2
  have hF1 : #{p ∈ N.primesBelow | S.i p = 1} ≤
      #{p ∈ N.primesBelow | ∀ q ∈ y₁.primesBelow, ¬ q ∣ S.i p} := by
    apply card_le_card
    intro p hp
    rw [mem_filter] at hp ⊢
    refine ⟨hp.1, fun q hq hqd => ?_⟩
    rw [hp.2] at hqd
    exact (Nat.mem_primesBelow.1 hq).2.ne_one (Nat.dvd_one.1 hqd)
  have hBs : #{p ∈ N.primesBelow | p ≤ S.B} ≤ S.B + 1 :=
    (card_le_card (fun p hp => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hp).2))).trans
      (card_range _).le
  have hsub : {p ∈ N.primesBelow | ∀ q ∈ y₀.primesBelow, ¬ q ∣ S.i p} ⊆
      {p ∈ N.primesBelow | S.i p = 1} ∪ {p ∈ N.primesBelow | p ≤ S.B} ∪
      {p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ y₀ ≤ q ∧
        (q : ℝ) ≤ √(N : ℝ) / Real.log N ^ 5 ∧ q ∣ S.i p} ∪
      {p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ √(N : ℝ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ √(N : ℝ) * Real.log N ∧ q ∣ p - 1} ∪
      {p ∈ N.primesBelow | S.B < p ∧ ∃ q : ℕ, q.Prime ∧ √(N : ℝ) * Real.log N < q ∧
        q ∣ S.i p} := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpN, hpy⟩ := hp
    have hpp := (Nat.mem_primesBelow.1 hpN).2
    simp only [mem_union, mem_filter]
    by_cases hi1 : S.i p = 1
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hpN, hi1⟩)))
    by_cases hB : p ≤ S.B
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hpN, hB⟩)))
    push_neg at hB
    have hdvd := S.i_dvd p hpp hB
    have h2 := hpp.two_le
    obtain ⟨q, hqdef⟩ : ∃ q, q = (S.i p).minFac := ⟨_, rfl⟩
    have hq : q.Prime := by rw [hqdef]; exact Nat.minFac_prime hi1
    have hqd : q ∣ S.i p := by rw [hqdef]; exact Nat.minFac_dvd _
    have hyq : y₀ ≤ q := by
      by_contra hlt
      push_neg at hlt
      exact hpy q (Nat.mem_primesBelow.2 ⟨hlt, hq⟩) hqd
    have hqp : q ∣ p - 1 := hqd.trans hdvd
    by_cases hX : (q : ℝ) ≤ √(N : ℝ) / Real.log N ^ 5
    · exact Or.inl (Or.inl (Or.inr ⟨hpN, q, hq, hyq, hX, hqd⟩))
    push_neg at hX
    by_cases hY : (q : ℝ) ≤ √(N : ℝ) * Real.log N
    · exact Or.inl (Or.inr ⟨hpN, q, hq, hX, hY, hqp⟩)
    push_neg at hY
    exact Or.inr ⟨hpN, hB, q, hq, hY, hqd⟩
  have hcov := (card_le_card hsub).trans (card_union5_le _ _ _ _ _)
  have hF1' : (#{p ∈ N.primesBelow | S.i p = 1} : ℝ) ≤
      #{p ∈ N.primesBelow | ∀ q ∈ y₁.primesBelow, ¬ q ∣ S.i p} := by exact_mod_cast hF1
  have hBs' : (#{p ∈ N.primesBelow | p ≤ S.B} : ℝ) ≤ S.B + 1 := by exact_mod_cast hBs
  have hcov' : (#{p ∈ N.primesBelow | ∀ q ∈ y₀.primesBelow, ¬ q ∣ S.i p} : ℝ) ≤
      #{p ∈ N.primesBelow | S.i p = 1} + #{p ∈ N.primesBelow | p ≤ S.B} +
      #{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ y₀ ≤ q ∧
        (q : ℝ) ≤ √(N : ℝ) / Real.log N ^ 5 ∧ q ∣ S.i p} +
      #{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ √(N : ℝ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ √(N : ℝ) * Real.log N ∧ q ∣ p - 1} +
      #{p ∈ N.primesBelow | S.B < p ∧ ∃ q : ℕ, q.Prime ∧ √(N : ℝ) * Real.log N < q ∧
        q ∣ S.i p} := by exact_mod_cast hcov
  have hup : (#{p ∈ N.primesBelow | S.i p = 1} : ℝ) / (Nat.primeCounting' N : ℝ) < D + ε := by
    rw [div_lt_iff₀ hpp]; linarith
  have hlow : D - ε < (#{p ∈ N.primesBelow | S.i p = 1} : ℝ) / (Nat.primeCounting' N : ℝ) := by
    rw [lt_div_iff₀ hpp]; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

end Artin

#print axioms Artin.sieveDensity2
