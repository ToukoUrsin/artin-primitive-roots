/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

STU: `Artin.splitThetaUpper : SplitThetaUpper` from the ported OMA explicit-formula bound `OMA.H0.qkg`.
Uses (by import) code adapted from lefttosolve2/open-math-agents (Apache-2.0), proofs/…parts.i.lean @ f9b050ed.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.Port.A0
import ArtinPrimitiveRoots.W.STUA

open Finset NumberField Ideal
open scoped Classical

namespace Artin

noncomputable section

/-- A completely split prime `p` has `qh K p = [K:ℚ] log p`. -/
theorem STU.qh_of_splits (K : Type*) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (hs : SplitsCompletely K p) :
    L0.qh K p = (Module.finrank ℚ K : ℝ) * Real.log p := by
  have : Fact p.Prime := ⟨hp⟩
  have hh := L0.qhc K p hp True (fun P => by
      rw [true_iff, ← Ideal.pow_inertiaDeg p P.val, (STU.ef_eq_one_of_splits K p hp hs P).2,
        pow_one])
    (fun P => (STU.ef_eq_one_of_splits K p hp hs P).1)
  simpa only [ite_true] using hh

theorem splitThetaUpper : SplitThetaUpper := by
  obtain ⟨C, _hC, hq⟩ := OMA.H0.qkg
  refine ⟨8 / 3, C, 55, fun K _ _ hRH N hN => ?_⟩
  have hlog : 4 ≤ Real.log N := by
    have h55 : (55 : ℝ) ≤ N := by exact_mod_cast hN
    have he : Real.exp 4 ≤ 55 := by
      have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 := Real.exp_one_lt_d9
      rw [h1]
      calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h2.le 4
        _ ≤ 55 := by norm_num
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have key := hq K hRH N hlog
  have hsub : {p ∈ N.primesBelow | SplitsCompletely K p} ⊆ Icc 1 N := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primesBelow] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.1.2.one_lt.le, hp.1.1.le⟩
  calc (Module.finrank ℚ K : ℝ) * splitTheta K N
      = ∑ p ∈ {p ∈ N.primesBelow | SplitsCompletely K p}, L0.qh K p := by
        rw [splitTheta, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_filter, Nat.mem_primesBelow] at hp
        rw [STU.qh_of_splits K p hp.1.2 hp.2]
    _ ≤ ∑ m ∈ Icc 1 N, L0.qh K m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => L0.v5 K m)
    _ ≤ _ := key

end

end Artin

#print axioms Artin.splitThetaUpper
