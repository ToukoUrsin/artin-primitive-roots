/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.W.SPLIT2

/-!
# SAN, part A: sanity checks for `SplitsCompletely` and `splitTheta`
-/

open Finset Polynomial NumberField
open scoped Classical

namespace Artin
namespace SAN

/-- General meaning of `SplitsCompletely`: `p` splits completely in `K` iff every prime of `𝓞 K`
over `p` has ramification index `1` and inertia degree `1`. -/
theorem splitsCompletely_iff_ramificationIdx_inertiaDeg (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) :
    SplitsCompletely K p ↔ ∀ P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K),
      P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1 := by
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  have hfin : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  let : Fintype (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)) := hfin.fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  rw [RingOfIntegers.rank] at hsum
  have hcard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard =
      ∑ _q : Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K), 1 := by
    rw [← Set.fintypeCard_eq_ncard]; simp
  have hpos : ∀ q : Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K),
      1 ≤ q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := fun q =>
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (q.1.ramificationIdx_pos ℤ).ne'
      (q.1.inertiaDeg_pos ℤ).ne')
  unfold SplitsCompletely
  rw [hcard, ← hsum]
  constructor
  · intro h P hP
    have h2 := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun q _ => hpos q)).mp h
      ⟨P, hP⟩ (Finset.mem_univ _)
    first | exact mul_eq_one.mp h2.symm | exact Nat.mul_eq_one_iff.mp h2.symm
  · intro h
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨h1, h2⟩ := h q.1 q.2
    rw [h1, h2]

/-- `ℤ → 𝓞 ℚ` is surjective. -/
theorem algebraMap_int_ringOfIntegers_rat_surjective :
    Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := fun x =>
  ⟨Rat.ringOfIntegersEquiv x, by
    rw [eq_intCast (algebraMap ℤ (𝓞 ℚ)), ← eq_intCast Rat.ringOfIntegersEquiv.symm,
      RingEquiv.symm_apply_apply]⟩

/-- Every prime splits completely in `ℚ`. -/
theorem splitsCompletely_rat (p : ℕ) (hp : p.Prime) : SplitsCompletely ℚ p := by
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  have key : ∀ Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 ℚ),
      Q = Ideal.map (algebraMap ℤ (𝓞 ℚ)) (Ideal.span {(p : ℤ)}) := by
    intro Q hQ
    have := hQ.2
    rw [Ideal.over_def Q (Ideal.span {(p : ℤ)}), Ideal.under_def,
      Ideal.map_comap_of_surjective _ algebraMap_int_ringOfIntegers_rat_surjective]
  obtain ⟨⟨P, hPprime, hPover⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 ℚ)
  have hP : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 ℚ) := ⟨hPprime, hPover⟩
  unfold SplitsCompletely
  rw [Module.finrank_self, Set.ncard_eq_one]
  exact ⟨P, Set.eq_singleton_iff_unique_mem.mpr ⟨hP, fun Q hQ => (key Q hQ).trans (key P hP).symm⟩⟩

/-- `splitTheta ℚ` is Chebyshev's `θ` (primes `< N`). -/
theorem splitTheta_rat (N : ℕ) : splitTheta ℚ N = ∑ p ∈ N.primesBelow, Real.log p := by
  unfold splitTheta
  rw [Finset.filter_true_of_mem fun p hp => splitsCompletely_rat p (Nat.prime_of_mem_primesBelow hp)]

/-- `3` does not split completely in `ℚ(i) = ℚ(ζ₂, (-1)^{1/2})`. -/
theorem not_splitsCompletely_three_gaussian : ¬ SplitsCompletely (KummerField (-1) 2) 3 := by
  rw [kummerSplitting (-1) 2 3 (by norm_num) (by norm_num) Nat.prime_three (by norm_num)]
  rintro ⟨-, h⟩
  revert h
  decide

/-- `5` splits completely in `ℚ(i)`. -/
theorem splitsCompletely_five_gaussian : SplitsCompletely (KummerField (-1) 2) 5 := by
  rw [kummerSplitting (-1) 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  refine ⟨by norm_num, ?_⟩
  decide

end SAN
end Artin
