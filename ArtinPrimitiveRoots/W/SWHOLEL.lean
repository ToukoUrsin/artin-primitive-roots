/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.W.SWHOLEA

/-! SWHOLE, part L: the fixed-level sieve (SieveLevel). -/

open Filter Finset Real
open scoped Topology

namespace Artin

noncomputable section
open scoped Classical

namespace SWHOLE

/-- Inclusion-exclusion for "no element of A divides f p". -/
theorem incl_excl (P A : Finset ℕ) (f : ℕ → ℕ) :
    ((#{p ∈ P | ∀ q ∈ A, ¬ q ∣ f p} : ℕ) : ℤ) =
      ∑ T ∈ A.powerset, (-1 : ℤ) ^ #T * ((#{p ∈ P | ∀ q ∈ T, q ∣ f p} : ℕ) : ℤ) := by
  have key : ∀ p, (if ∀ q ∈ A, ¬ q ∣ f p then (1 : ℤ) else 0) =
      ∑ T ∈ A.powerset, (-1 : ℤ) ^ #T * (if ∀ q ∈ T, q ∣ f p then 1 else 0) := by
    intro p
    have h1 : A.powerset.filter (fun T => ∀ q ∈ T, q ∣ f p) = (A.filter (· ∣ f p)).powerset := by
      ext T
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        exact mem_filter.2 ⟨h1 hx, h2 x hx⟩
      · intro h
        exact ⟨fun x hx => (mem_filter.1 (h hx)).1, fun x hx => (mem_filter.1 (h hx)).2⟩
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, h1, sum_powerset_neg_one_pow_card]
    by_cases hc : ∀ q ∈ A, ¬ q ∣ f p
    · rw [if_pos hc, if_pos]
      exact filter_eq_empty_iff.2 hc
    · rw [if_neg hc, if_neg]
      intro he
      exact hc (filter_eq_empty_iff.1 he)
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [key]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_sum]

end SWHOLE

open SWHOLE in
theorem sieveLevel_w : SieveLevel := by
  unfold SieveLevel IndexSieve.LevelStatement
  intro S y
  have hC : 0 ≤ S.C := C_nonneg S
  set A := y.primesBelow with hA
  have hAp : ∀ T ∈ A.powerset, ∀ q ∈ T, q.Prime := fun T hT q hq =>
    (Nat.mem_primesBelow.1 (mem_powerset.1 hT hq)).2
  set L := ∑ q ∈ A, Real.log (q : ℝ) with hL
  have hL0 : 0 ≤ L := sum_nonneg fun q _ => Real.log_natCast_nonneg q
  apply tendsto_of_err (K := 2 ^ #A * (S.C * (1 + L)) * 4096)
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hN2 : 2 ≤ N := by omega
  have h' : (#{p ∈ N.primesBelow | ∀ q ∈ A, ¬ q ∣ S.i p} : ℝ) =
      ∑ T ∈ A.powerset, (-1 : ℝ) ^ #T * (#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ S.i p} : ℝ) := by
    exact_mod_cast incl_excl N.primesBelow A S.i
  have hdiff : (#{p ∈ N.primesBelow | ∀ q ∈ A, ¬ q ∣ S.i p} : ℝ) -
      S.level y * (Nat.primeCounting' N : ℝ) =
      ∑ T ∈ A.powerset, (-1 : ℝ) ^ #T * ((#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ S.i p} : ℝ) -
        S.w T * (Nat.primeCounting' N : ℝ)) := by
    rw [h', IndexSieve.level, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun T _ => by ring
  rw [hdiff]
  have hlN := one_le_log hN
  have hk : Real.log N + L ≤ (1 + L) * Real.log N ^ 2 := by
    have e1 : (1 : ℝ) ≤ Real.log N ^ 2 := one_le_pow₀ hlN
    nlinarith [mul_nonneg (sub_nonneg.2 hlN) (zero_le_one.trans hlN), mul_nonneg hL0 (sub_nonneg.2 e1)]
  have hk2 : √(N : ℝ) * (Real.log N + L) ≤ (1 + L) * (√(N : ℝ) * Real.log N ^ 2) := by
    calc √(N : ℝ) * (Real.log N + L) ≤ √(N : ℝ) * ((1 + L) * Real.log N ^ 2) :=
          mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _)
      _ = (1 + L) * (√(N : ℝ) * Real.log N ^ 2) := by ring
  have hk3 : (1 + L) * (√(N : ℝ) * Real.log N ^ 2) ≤ (1 + L) * (4096 * ((N : ℝ) / Real.log N ^ 2)) :=
    mul_le_mul_of_nonneg_left (sqrt_mul_log_sq_le N) (by linarith)
  calc _ ≤ ∑ T ∈ A.powerset, |(-1 : ℝ) ^ #T * ((#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ S.i p} : ℝ) -
        S.w T * (Nat.primeCounting' N : ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ A.powerset, S.C * √(N : ℝ) * (Real.log N + L) := by
        refine sum_le_sum fun T hT => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine (S.count T (hAp T hT) N hN2).trans ?_
        have hlogs : ∑ q ∈ T, Real.log (q : ℝ) ≤ L :=
          sum_le_sum_of_subset_of_nonneg (mem_powerset.1 hT) (fun q _ _ => Real.log_natCast_nonneg q)
        have : 0 ≤ S.C * √(N : ℝ) := mul_nonneg hC (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = 2 ^ #A * (S.C * (√(N : ℝ) * (Real.log N + L))) := by
        rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 ^ #A * (S.C * ((1 + L) * (4096 * ((N : ℝ) / Real.log N ^ 2)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (hk2.trans hk3) hC
    _ = 2 ^ #A * (S.C * (1 + L)) * 4096 * ((N : ℝ) / Real.log N ^ 2) := by ring

end

end Artin
