/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Second interface file.

Route B to Hooley's theorem.  The analytic input is taken in the weaker form that can actually be
proved from the functional equation by a smoothed explicit formula: an *upper bound* for the
θ-function of completely split primes that is uniform in the field (`SplitThetaUpper`), and the
asymptotic for each fixed field (`SplitThetaAsymp`).  The sieve is restated accordingly
(`IndexSieve2`): densities for fixed finite sets of primes, and a uniform upper bound for single
primes.  The "small" range ends at `√N / log⁵ N` instead of `√N / log³ N`.
-/
import ArtinPrimitiveRoots.Interfaces

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace Artin

noncomputable section
open scoped Classical

/-! ## Analytic input -/

/-- `θ`-function of the completely split primes: `∑_{p < N, p splits completely in K} log p`. -/
def splitTheta (K : Type*) [Field K] [NumberField K] (N : ℕ) : ℝ :=
  ∑ p ∈ {p ∈ N.primesBelow | SplitsCompletely K p}, Real.log p

/-- Under RH for `ζ_K`: `[K:ℚ] θ_split(N) ≤ A N + C √N log² N (log |d_K| + [K:ℚ])`, with absolute
constants (every completely split `p` carries `[K:ℚ]` prime ideals of norm `p`, so the left side
is at most `ψ_K(N)`). -/
def SplitThetaUpper : Prop :=
  ∃ A C : ℝ, ∃ N₀ : ℕ, ∀ (K : Type) [Field K] [NumberField K], DedekindZetaRH K →
    ∀ N : ℕ, N₀ ≤ N →
      (Module.finrank ℚ K : ℝ) * splitTheta K N ≤
        A * N + C * √(N : ℝ) * Real.log N ^ 2 *
          (Real.log ((NumberField.discr K).natAbs : ℝ) + Module.finrank ℚ K)

/-- Under RH for `ζ_K`, `K/ℚ` Galois: `[K:ℚ] θ_split(N) ∼ N` (prime ideal theorem; the prime
ideals of degree `≥ 2` and the ramified ones contribute `O(√N log N)`). -/
def SplitThetaAsymp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], DedekindZetaRH K →
    Tendsto (fun N : ℕ => (Module.finrank ℚ K : ℝ) * splitTheta K N / (N : ℝ)) atTop (𝓝 1)

/-! ## Kummer fields -/

/-- For each squarefree `k` the primes with `k ∣ index a p` have density `1 / [ℚ(ζ_k, a^{1/k}) : ℚ]`. -/
def KummerDensity (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    Tendsto (fun N : ℕ => (kummerCount a k N : ℝ) / (Nat.primeCounting' N : ℝ)) atTop
      (𝓝 ((Module.finrank ℚ (KummerField a k) : ℝ)⁻¹))

/-- Uniform upper bound for single primes `q`:
`P(N, q) log N ≤ A N / n_q + C √N log³ N`. -/
def KummerSingleUpper (a : ℤ) : Prop :=
  ∃ A C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime →
    (kummerCount a q N : ℝ) * Real.log N ≤
      A * N / (Module.finrank ℚ (KummerField a q) : ℝ) + C * √(N : ℝ) * Real.log N ^ 3

/-- `|d_K| ≤ (q² |a|)^[K:ℚ]` for `K = ℚ(ζ_q, a^{1/q})`, `q` prime. -/
def KummerDiscBound : Prop :=
  ∀ (a : ℤ) (q : ℕ), a ≠ 0 → q.Prime →
    (NumberField.discr (KummerField a q)).natAbs ≤
      (q ^ 2 * a.natAbs) ^ Module.finrank ℚ (KummerField a q)

def AnalyticBridgeUpper : Prop :=
  SplitThetaUpper → KummerSplitting → KummerDiscBound →
    ∀ a : ℤ, a ≠ 0 → HooleyHypothesis a → KummerSingleUpper a

def AnalyticBridgeDensity : Prop :=
  SplitThetaAsymp → KummerGalois → KummerSplitting →
    ∀ a : ℤ, a ≠ 0 → HooleyHypothesis a → KummerDensity a

/-! ## The sieve, second form -/

structure IndexSieve2 where
  i : ℕ → ℕ
  B : ℕ
  w : Finset ℕ → ℝ
  u : ℕ → ℝ
  A : ℝ
  C : ℝ
  c : ℝ
  N₀ : ℕ
  i_dvd : ∀ p : ℕ, p.Prime → B < p → i p ∣ p - 1
  dens : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ i p} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (w T))
  single : ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime →
    (#{p ∈ N.primesBelow | q ∣ i p} : ℝ) * Real.log N ≤
      A * N * u q + C * √(N : ℝ) * Real.log N ^ 3
  u_nonneg : ∀ q : ℕ, 0 ≤ u q
  summable : Summable fun q : Nat.Primes => u q
  ord : ∀ z N : ℕ,
    (#{p ∈ N.primesBelow | B < p ∧ p - 1 ≤ z * i p} : ℝ) ≤ c * ((z : ℝ) ^ 2 + 1)

namespace IndexSieve2

variable (S : IndexSieve2)

/-- The inclusion–exclusion main term at level `y`. -/
def level (y : ℕ) : ℝ := ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T * S.w T

def DensityStatement : Prop :=
  ∃ D : ℝ, Tendsto S.level atTop (𝓝 D) ∧
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | S.i p = 1} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 D)

end IndexSieve2

/-- Middle range for route B: primes `p < N` such that `p - 1` has a prime factor in
`(√N / log⁵ N, √N log N]` have density `0` among the primes. -/
def MiddleRangeSmall2 : Prop :=
  Tendsto (fun N : ℕ =>
    (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ √(N : ℝ) / Real.log N ^ 5 < q ∧
      (q : ℝ) ≤ √(N : ℝ) * Real.log N ∧ q ∣ p - 1} : ℝ) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0)

def MiddleFromBT2 : Prop := WeakBrunTitchmarsh → MiddleRangeSmall2

/-- Hooley's sieve, second form. -/
def SieveDensity2 : Prop := ∀ S : IndexSieve2, MiddleRangeSmall2 → S.DensityStatement

def KummerSieve2 : Prop :=
  IndexLemmas → OrderBound → ∀ (a : ℤ) (h : ℕ) (s : ℤ), 2 ≤ |a| → h ≠ 0 →
    KummerDensity a → KummerSingleUpper a →
    (∀ k : ℕ, Squarefree k →
      ((Module.finrank ℚ (KummerField a k) : ℝ))⁻¹ = kummerWeight h s k) →
    ∃ S : IndexSieve2, S.i = index a ∧ S.w = fun T => kummerWeight h s (∏ q ∈ T, q)

end

end Artin
