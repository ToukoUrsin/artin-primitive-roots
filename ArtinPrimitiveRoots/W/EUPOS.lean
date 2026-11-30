/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

open Finset

namespace Artin

lemma eupos_lf_pos (h q : ℕ) (hq : q.Prime) : 0 < localFactor h q := by
  unfold localFactor
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hg : (0:ℝ) < (Nat.gcd q h : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left h hq.pos
  apply div_pos hg
  nlinarith

lemma eupos_lf_le (h q : ℕ) (hq : q.Prime) : localFactor h q ≤ 1 / ((q:ℝ) - 1) := by
  unfold localFactor
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hg : (Nat.gcd q h : ℝ) ≤ q := by exact_mod_cast Nat.gcd_le_left h hq.pos
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

lemma eupos_lf_le_half (h q : ℕ) (hq : q.Prime) (hh : Odd h) : localFactor h q ≤ 1 / 2 := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rcases Nat.coprime_or_dvd_of_prime hq h with hc | hd
  · unfold localFactor
    rw [Nat.Coprime.gcd_eq_one hc, Nat.cast_one, div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  · have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hh) (even_iff_two_dvd.mpr hd)
    have h3 : (3:ℝ) ≤ q := by
      have := hq.two_le
      exact_mod_cast (show 3 ≤ q by omega)
    calc localFactor h q ≤ 1 / ((q:ℝ) - 1) := eupos_lf_le h q hq
      _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith

lemma eupos_summable (h : ℕ) (hh : 0 < h) :
    Summable (fun q : Nat.Primes => localFactor h q) := by
  have hs : Summable (fun n : ℕ => (2 * h : ℝ) * (1 / (n:ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  have hs' := hs.comp_injective (i := fun q : Nat.Primes => (q : ℕ)) Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun q => (eupos_lf_pos h q q.prop).le) (fun q => ?_) hs'
  have hq : (q : ℕ).Prime := q.prop
  show localFactor h q ≤ (2 * h : ℝ) * (1 / ((q : ℕ) : ℝ) ^ 2)
  unfold localFactor
  have h2 : (2:ℝ) ≤ (q : ℕ) := by exact_mod_cast hq.two_le
  have hg : (Nat.gcd q h : ℝ) ≤ h := by exact_mod_cast Nat.gcd_le_right (m := (q : ℕ)) hh
  have h0 : (0:ℝ) ≤ h := by positivity
  have hpos : (0:ℝ) < ((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1) := by nlinarith
  calc (Nat.gcd q h : ℝ) / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))
      ≤ (h : ℝ) / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)) := div_le_div_of_nonneg_right hg hpos.le
    _ ≤ (2 * h : ℝ) / ((q : ℕ) : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ hpos (by positivity)]
        have : 0 ≤ (h : ℝ) * ((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 2) :=
          mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith)
        nlinarith
    _ = (2 * h : ℝ) * (1 / ((q : ℕ) : ℝ) ^ 2) := by ring

/-- The factor `t_q = -g(q)/(1-g(q))` of the entanglement correction. -/
noncomputable def euposT (h q : ℕ) : ℝ := -(localFactor h q) / (1 - localFactor h q)

lemma eupos_t_bounds (h q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hh : Odd h) :
    -1 ≤ euposT h q ∧ euposT h q < 0 ∧ (q ≠ 3 → -(1/3) ≤ euposT h q) := by
  unfold euposT
  have hg0 := eupos_lf_pos h q hq
  have hg1 := eupos_lf_le_half h q hq hh
  have hd : 0 < 1 - localFactor h q := by linarith
  refine ⟨?_, div_neg_of_neg_of_pos (by linarith) hd, fun hq3 => ?_⟩
  · rw [le_div_iff₀ hd]; linarith
  · have h5 : 5 ≤ q := by
      have := hq.two_le
      by_contra hlt
      push Not at hlt
      interval_cases q <;> first | omega | exact absurd hq (by norm_num)
    have h5' : (5:ℝ) ≤ q := by exact_mod_cast h5
    have hg4 : localFactor h q ≤ 1 / 4 :=
      (eupos_lf_le h q hq).trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    rw [le_div_iff₀ hd]; linarith

lemma eupos_prod_lt_one (h : ℕ) (hh : Odd h) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) (hne : S.Nonempty) : ∏ q ∈ S, euposT h q < 1 := by
  by_cases hex : ∃ q ∈ S, q ≠ 3
  · obtain ⟨q, hqS, hq3⟩ := hex
    have habs : |∏ r ∈ S, euposT h r| ≤ 1 / 3 := by
      rw [Finset.abs_prod, ← Finset.mul_prod_erase S _ hqS]
      have hb := eupos_t_bounds h q (hS q hqS).1 (hS q hqS).2 hh
      have h1 : |euposT h q| ≤ 1 / 3 := by
        rw [abs_le]; constructor <;> linarith [hb.2.2 hq3, hb.2.1]
      have h2 : ∏ r ∈ S.erase q, |euposT h r| ≤ 1 := by
        refine Finset.prod_le_one₀ (fun r _ => abs_nonneg _) (fun r hr => ?_)
        have hrS := Finset.mem_of_mem_erase hr
        have hb' := eupos_t_bounds h r (hS r hrS).1 (hS r hrS).2 hh
        rw [abs_le]; constructor <;> linarith [hb'.1, hb'.2.1]
      calc |euposT h q| * ∏ r ∈ S.erase q, |euposT h r| ≤ 1 / 3 * 1 :=
            mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
        _ = 1 / 3 := by norm_num
    linarith [le_abs_self (∏ r ∈ S, euposT h r)]
  · push Not at hex
    have hS3 : S = {3} := by
      obtain ⟨q, hq⟩ := hne
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨by rw [← hex q hq]; exact hq, hex⟩
    rw [hS3, Finset.prod_singleton]
    linarith [(eupos_t_bounds h 3 (by norm_num) (by norm_num) hh).2.1]

theorem eulerPos : EulerPos := by
  intro h s hh hs hs1
  unfold hooleyDensity
  have hpos : ∀ q : Nat.Primes, 0 < 1 - localFactor h q := fun q => by
    have := eupos_lf_le_half h q q.prop hh
    linarith
  have hsum : Summable (fun q : Nat.Primes => Real.log (1 - localFactor h q)) := by
    have := Real.summable_log_one_add_of_summable (eupos_summable h hh.pos).neg
    exact this.congr (fun q => by simp only [sub_eq_add_neg])
  have h1 : 0 < ∏' q : Nat.Primes, (1 - localFactor h q) := by
    rw [← Real.rexp_tsum_eq_tprod hpos hsum]
    exact Real.exp_pos _
  apply mul_pos h1
  split_ifs with h4
  · have hodd : ¬ 2 ∣ s.natAbs := by
      intro h2
      obtain ⟨k, hk⟩ := Int.ofNat_dvd_left.mpr h2
      unfold Int.ModEq at h4
      omega
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact not_squarefree_zero hs
    have hsm1 : s ≠ -1 := by
      rintro rfl
      unfold Int.ModEq at h4
      omega
    have hgt : 1 < s.natAbs := by
      rcases Int.natAbs_eq s with he | he <;> omega
    apply sub_pos.mpr
    apply eupos_prod_lt_one h hh
    · intro q hq
      rw [Nat.mem_primeFactors] at hq
      refine ⟨hq.1, ?_⟩
      rintro rfl
      exact hodd hq.2.1
    · exact Nat.nonempty_primeFactors.mpr hgt
  · simp

end Artin

#print axioms Artin.eulerPos
