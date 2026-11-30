/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

STU: `Artin.splitThetaUpper : SplitThetaUpper` from the ported OMA explicit-formula bound `OMA.H0.qkg`.
Uses (by import) code adapted from lefttosolve2/open-math-agents (Apache-2.0), proofs/…parts.i.lean @ f9b050ed.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

open Finset NumberField Ideal
open scoped Classical

namespace Artin.STU

noncomputable section

/-- If `p` splits completely (`[K:ℚ]` primes above `p`), every prime above `p` has `e = f = 1`.
No Galois hypothesis: from `∑_P e_P f_P = [K:ℚ]` with `[K:ℚ]` summands, each `≥ 1`. -/
theorem ef_eq_one_of_splits (K : Type*) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (hs : SplitsCompletely K p) (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    P.val.ramificationIdx ℤ = 1 ∧ P.val.inertiaDeg ℤ = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  rw [RingOfIntegers.rank] at h
  have hcard : Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hs
  have hpos : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      1 ≤ q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    intro q
    have : q.1.IsPrime := q.2.1
    exact Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (q.1.ramificationIdx_pos ℤ).ne' (Ideal.inertiaDeg_pos q.1 ℤ).ne')
  have hP : P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ = 1 := by
    by_contra hne
    have h2 : 1 < P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := lt_of_le_of_ne (hpos P) (Ne.symm hne)
    have hlt : ∑ _q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), (1 : ℕ) <
        ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
      Finset.sum_lt_sum (fun q _ => hpos q) ⟨P, Finset.mem_univ _, h2⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hlt
    omega
  exact ⟨Nat.eq_one_of_mul_eq_one_right hP, Nat.eq_one_of_mul_eq_one_left hP⟩

end

end Artin.STU
