/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Shared definitions and the *named statements* (as `Prop`s) of every piece of the proof.

A piece `Foo : Prop` is proved by a theorem `Artin.foo : Foo` in its own file.
`Main.lean` composes the pieces; any piece that is not proved stays an explicitly
named hypothesis of the main theorems.
-/
import Mathlib
import ArtinPrimitiveRoots.Statement

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace Artin

noncomputable section
open scoped Classical

/-! ## Basic objects -/

/-- The index `(p - 1) / ord_p(a)` of `a` modulo `p` (it is `0` when `p ∣ a`, as `orderOf 0 = 0`). -/
def index (a : ℤ) (p : ℕ) : ℕ := (p - 1) / orderOf (a : ZMod p)

/-- The Kummer field `ℚ(ζ_k, a^{1/k})`, exactly as in `HooleyHypothesis`. -/
abbrev KummerField (a : ℤ) (k : ℕ) : Type := (X ^ k - C (a : ℚ) : ℚ[X]).SplittingField

instance instNumberFieldKummerField (a : ℤ) (k : ℕ) : NumberField (KummerField a k) :=
  NumberField.of_module_finite ℚ _

/-- Hooley's `P(x, k)`: the number of primes `p < N` with `p ∤ a`, `k ∣ p - 1` and
`a ^ ((p - 1) / k) ≡ 1 (mod p)`. -/
def kummerCount (a : ℤ) (k N : ℕ) : ℕ :=
  #{p ∈ N.primesBelow | ¬ ((p : ℕ) : ℤ) ∣ a ∧ k ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / k) = 1}

/-- The logarithmic integral `∫_2^x dt / log t`. -/
def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- `p` splits completely in the number field `K`: exactly `[K : ℚ]` prime ideals of `𝓞 K`
lie over `p`. -/
def SplitsCompletely (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = Module.finrank ℚ K

/-- The number of primes `p < N` that split completely in `K`. -/
def splitCount (K : Type*) [Field K] [NumberField K] (N : ℕ) : ℕ :=
  #{p ∈ N.primesBelow | SplitsCompletely K p}

/-! ## The analytic gap -/

/-- **Effective Chebotarev under RH (Lagarias–Odlyzko 1977; Serre 1981, Thm 4 with Prop. 6),
for the trivial conjugacy class.** There is an absolute constant `c` such that for every
Galois number field `K/ℚ` whose Dedekind zeta function satisfies RH, and all `N ≥ 2`,
`|#{p < N : p splits completely in K} - li(N)/[K:ℚ]| ≤ c √N (log N + log [K:ℚ] + ∑_{p ∣ d_K} log p)`. -/
def EffectiveChebotarev : Prop :=
  ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], DedekindZetaRH K →
    ∀ N : ℕ, 2 ≤ N →
      |(splitCount K N : ℝ) - li N / (Module.finrank ℚ K : ℝ)| ≤
        c * √(N : ℝ) * (Real.log N + Real.log (Module.finrank ℚ K) +
          ∑ p ∈ (NumberField.discr K).natAbs.primeFactors, Real.log p)

/-! ## Elementary pieces -/

def IndexLemmas : Prop :=
  (∀ (a : ℤ) (p : ℕ), p.Prime → (index a p = 1 ↔ orderOf (a : ZMod p) = p - 1)) ∧
  (∀ (a : ℤ) (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ a → index a p ∣ p - 1) ∧
  (∀ (a : ℤ) (p k : ℕ), p.Prime → ¬ (p : ℤ) ∣ a →
    (k ∣ index a p ↔ k ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / k) = 1)) ∧
  (∀ (a : ℤ) (p : ℕ), p.Prime → (p : ℤ) ∣ a → index a p = 0)

/-- `S(a)` has density `D` in the primes iff `#{p < N : index a p = 1} / π'(N) → D`. -/
def DensityTranslation : Prop :=
  ∀ (a : ℤ) (D : ℝ), (S a).HasDensity D {p | p.Prime} ↔
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | index a p = 1} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 D)

/-- Hooley's order trick: few primes have small `ord_p(a)`. -/
def OrderBound : Prop :=
  ∀ a : ℤ, 2 ≤ |a| → ∃ c : ℝ, ∀ z N : ℕ,
    (#{p ∈ N.primesBelow | ¬ ((p : ℕ) : ℤ) ∣ a ∧ p - 1 ≤ z * index a p} : ℝ) ≤ c * ((z : ℝ) ^ 2 + 1)

/-- A weak Brun–Titchmarsh inequality for the progressions `1 mod q`. -/
def WeakBrunTitchmarsh : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, q.Prime → (q : ℝ) ≤ √(N : ℝ) * Real.log N →
    (#{p ∈ N.primesBelow | q ∣ p - 1} : ℝ) ≤ C * N / (q * Real.log N ^ (1 / 4 : ℝ))

/-- Chebyshev-type bound for `∑ 1/q` over primes in the window `(√N / log³ N, √N log N]`. -/
def PrimeRecipWindow : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∑ q ∈ {q ∈ N.primesBelow | √(N : ℝ) / Real.log N ^ 3 < ((q : ℕ) : ℝ) ∧ ((q : ℕ) : ℝ) ≤ √(N : ℝ) * Real.log N},
      (1 / (q : ℝ)) ≤ C * Real.log (Real.log N) / Real.log N

/-- Hooley's middle range: primes `p < N` such that `p - 1` has a prime factor in
`(√N / log³ N, √N log N]` have density `0` among the primes. -/
def MiddleRangeSmall : Prop :=
  Tendsto (fun N : ℕ =>
    (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ √(N : ℝ) / Real.log N ^ 3 < q ∧
      (q : ℝ) ≤ √(N : ℝ) * Real.log N ∧ q ∣ p - 1} : ℝ) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0)

def MiddleFromBT : Prop := WeakBrunTitchmarsh → PrimeRecipWindow → MiddleRangeSmall

/-! ## The abstract sieve -/

/-- Data for Hooley's sieve: an "index" function `i` on primes, weights `w T` (the density of
primes `p` with `q ∣ i p` for all `q ∈ T`), with a square-root error term, summable weights at
single primes, and the order bound. -/
structure IndexSieve where
  i : ℕ → ℕ
  B : ℕ
  w : Finset ℕ → ℝ
  C : ℝ
  c : ℝ
  i_dvd : ∀ p : ℕ, p.Prime → B < p → i p ∣ p - 1
  count : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) → ∀ N : ℕ, 2 ≤ N →
    |(#{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ i p} : ℝ) - w T * (Nat.primeCounting' N : ℝ)| ≤
      C * √(N : ℝ) * (Real.log N + ∑ q ∈ T, Real.log q)
  summable : Summable fun q : Nat.Primes => w {(q : ℕ)}
  ord : ∀ z N : ℕ,
    (#{p ∈ N.primesBelow | B < p ∧ p - 1 ≤ z * i p} : ℝ) ≤ c * ((z : ℝ) ^ 2 + 1)

namespace IndexSieve

variable (S : IndexSieve)

/-- The inclusion–exclusion main term at level `y`. -/
def level (y : ℕ) : ℝ := ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T * S.w T

def LevelStatement : Prop :=
  ∀ y : ℕ, Tendsto (fun N : ℕ =>
    (#{p ∈ N.primesBelow | ∀ q ∈ y.primesBelow, ¬ q ∣ S.i p} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 (S.level y))

def SmallRangeStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y → ∀ᶠ N : ℕ in atTop,
    (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ y ≤ q ∧
      (q : ℝ) ≤ √(N : ℝ) / Real.log N ^ 3 ∧ q ∣ S.i p} : ℝ) ≤ ε * (Nat.primeCounting' N : ℝ)

def LargeRangeStatement : Prop :=
  Tendsto (fun N : ℕ =>
    (#{p ∈ N.primesBelow | S.B < p ∧ ∃ q : ℕ, q.Prime ∧ √(N : ℝ) * Real.log N < q ∧
      q ∣ S.i p} : ℝ) / (Nat.primeCounting' N : ℝ)) atTop (𝓝 0)

def DensityStatement : Prop :=
  ∃ D : ℝ, Tendsto S.level atTop (𝓝 D) ∧
    Tendsto (fun N : ℕ => (#{p ∈ N.primesBelow | S.i p = 1} : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop (𝓝 D)

end IndexSieve

def SieveLevel : Prop := ∀ S : IndexSieve, S.LevelStatement
def SieveSmall : Prop := ∀ S : IndexSieve, S.SmallRangeStatement
def SieveLarge : Prop := ∀ S : IndexSieve, S.LargeRangeStatement
/-- Hooley's sieve: the primes with index `1` have density `lim_y level y`. -/
def SieveDensity : Prop := ∀ S : IndexSieve, MiddleRangeSmall → S.DensityStatement
def SieveAssembly : Prop := SieveLevel → SieveSmall → SieveLarge → SieveDensity

/-! ## Kummer fields -/

def KummerGalois : Prop := ∀ (a : ℤ) (k : ℕ), IsGalois ℚ (KummerField a k)

def KummerDegreeLe : Prop :=
  ∀ (a : ℤ) (k : ℕ), k ≠ 0 → Module.finrank ℚ (KummerField a k) ≤ k * Nat.totient k

/-- Splitting criterion in `ℚ(ζ_k, a^{1/k})` for `p ∤ k a`. -/
def KummerSplitting : Prop :=
  ∀ (a : ℤ) (k p : ℕ), a ≠ 0 → k ≠ 0 → p.Prime → ¬ (p : ℤ) ∣ k * a →
    (SplitsCompletely (KummerField a k) p ↔
      k ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / k) = 1)

/-- Only primes dividing `k a` ramify in `ℚ(ζ_k, a^{1/k})`. -/
def KummerRamification : Prop :=
  ∀ (a : ℤ) (k p : ℕ), a ≠ 0 → k ≠ 0 → p.Prime →
    (p : ℤ) ∣ NumberField.discr (KummerField a k) → (p : ℤ) ∣ k * a

/-- Hooley's counting estimate `P(N, k) = li(N)/n_k + O_a(√N log(kN))`. -/
def KummerCountBound (a : ℤ) : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, Squarefree k → ∀ N : ℕ, 2 ≤ N →
    |(kummerCount a k N : ℝ) - li N / (Module.finrank ℚ (KummerField a k) : ℝ)| ≤
      C * √(N : ℝ) * (Real.log N + Real.log k)

def ChebotarevBridge : Prop :=
  EffectiveChebotarev → KummerGalois → KummerSplitting → KummerRamification → KummerDegreeLe →
    ∀ a : ℤ, a ≠ 0 → HooleyHypothesis a → KummerCountBound a

/-- `√s ∈ ℚ(ζ_k)` and `2 ∣ k`: the only source of entanglement for squarefree `k`. -/
def entangled (s : ℤ) (k : ℕ) : Prop := 2 ∣ k ∧ s ≡ 1 [ZMOD 4] ∧ s ∣ (k : ℤ)

/-- The degree of `ℚ(ζ_k, a^{1/k})`, `a = b ^ h` with `b = s c²` not a perfect power, `h` odd,
`k` squarefree: `k φ(k) / (gcd(k, h) ε)` with `ε = 2` iff `2 ∣ k` and `√b ∈ ℚ(ζ_k)`. -/
def KummerDegree : Prop :=
  ∀ (b s c : ℤ) (h k : ℕ), b = s * c ^ 2 → Squarefree s →
    (∀ (n : ℤ) (m : ℕ), 2 ≤ m → b ≠ n ^ m) → Odd h → Squarefree k →
    Module.finrank ℚ (KummerField (b ^ h) k) * (Nat.gcd k h * (if entangled s k then 2 else 1)) =
      k * Nat.totient k

def NotPowInCyclotomic : Prop :=
  ∀ (q n : ℕ), q.Prime → q ≠ 2 → n ≠ 0 →
    ∀ (K : Type) [Field K] [CharZero K] [IsCyclotomicExtension {n} ℚ K] (x : ℚ),
      (¬ ∃ y : ℚ, y ^ q = x) → ¬ ∃ y : K, y ^ q = algebraMap ℚ K x

def SqrtInCyclotomic : Prop :=
  ∀ (s : ℤ) (k : ℕ), Squarefree s → s ≠ 1 → Squarefree k →
    ∀ (K : Type) [Field K] [CharZero K] [IsCyclotomicExtension {k} ℚ K],
      ((∃ y : K, y ^ 2 = (s : K)) ↔ s ≡ 1 [ZMOD 4] ∧ s ∣ (k : ℤ))

def KummerDegreeAssembly : Prop := NotPowInCyclotomic → SqrtInCyclotomic → KummerDegree

/-! ## Densities -/

/-- `g(q) = gcd(q, h) / (q (q - 1))`. -/
def localFactor (h q : ℕ) : ℝ := (Nat.gcd q h : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))

/-- The predicted `1 / [ℚ(ζ_k, a^{1/k}) : ℚ]`. -/
def kummerWeight (h : ℕ) (s : ℤ) (k : ℕ) : ℝ :=
  (Nat.gcd k h : ℝ) * (if entangled s k then 2 else 1) / ((k : ℝ) * (Nat.totient k : ℝ))

/-- The density predicted by Hooley's theorem for `a = b ^ h`, `b = s c²`. -/
def hooleyDensity (h : ℕ) (s : ℤ) : ℝ :=
  (∏' q : Nat.Primes, (1 - localFactor h q)) *
    (1 - if s ≡ 1 [ZMOD 4] then
      ∏ q ∈ s.natAbs.primeFactors, (-(localFactor h q) / (1 - localFactor h q)) else 0)

def EulerLimit : Prop :=
  ∀ (h : ℕ) (s : ℤ), Odd h → Squarefree s → s ≠ 1 →
    Tendsto (fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
      (-1 : ℝ) ^ #T * kummerWeight h s (∏ q ∈ T, q)) atTop (𝓝 (hooleyDensity h s))

def EulerPos : Prop :=
  ∀ (h : ℕ) (s : ℤ), Odd h → Squarefree s → s ≠ 1 → 0 < hooleyDensity h s

def EulerPow : Prop :=
  ∀ (m : ℕ) (s : ℤ), Odd m → ¬ s ≡ 1 [ZMOD 4] →
    hooleyDensity m s = ArtinConstant * powCorrectionFactor m

def EulerEntangled : Prop :=
  ∀ (m b : ℕ), Odd m → b.squarefreePart ≡ 1 [MOD 4] →
    hooleyDensity m (b.squarefreePart : ℤ) =
      ArtinConstant * powCorrectionFactor m * entanglementFactor b m

/-! ## Glue -/

def KummerSieve : Prop :=
  IndexLemmas → OrderBound → ∀ (a : ℤ) (h : ℕ) (s : ℤ), 2 ≤ |a| → h ≠ 0 → KummerCountBound a →
    (∀ k : ℕ, Squarefree k →
      ((Module.finrank ℚ (KummerField a k) : ℝ))⁻¹ = kummerWeight h s k) →
    ∃ S : IndexSieve, S.i = index a ∧ S.w = fun T => kummerWeight h s (∏ q ∈ T, q)

def RootDecomposition : Prop :=
  ∀ a : ℤ, ¬ IsSquare a → a ≠ -1 →
    ∃ (b s c : ℤ) (h : ℕ), a = b ^ h ∧ Odd h ∧ b = s * c ^ 2 ∧ Squarefree s ∧ s ≠ 1 ∧
      ∀ (n : ℤ) (m : ℕ), 2 ≤ m → b ≠ n ^ m

/-- `Nat.squarefreePart` really is the squarefree part. -/
def SquarefreePartSpec : Prop :=
  ∀ n : ℕ, n ≠ 0 → Squarefree n.squarefreePart ∧ ∃ c : ℕ, n = n.squarefreePart * c ^ 2

/-- Hooley's hypothesis for the non-abelian fields only (`k ≥ 3`). -/
def HooleyHypothesisGeThree (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k → 3 ≤ k → DedekindZetaRH (KummerField a k)

end

end Artin
