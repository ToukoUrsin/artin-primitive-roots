/-
Copy of the definitions of
`FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean` from
google-deepmind/formal-conjectures, Apache 2.0, Copyright 2025 The Formal Conjectures Authors.
Only the `module`/`public` keywords and the `@[category ...]` attributes were dropped.
`S`, `ArtinConstant`, `powCorrectionFactor`, `entanglementFactor` are verbatim from commit 04b019a1.
`IsDedekindZeta`, `DedekindZetaRH`, `HooleyHypothesis` are the version before FC moved the first
two to `Millennium/RiemannHypothesis.lean` under the names `ERH.IsDedekindZeta`,
`ERH.ExtendedRiemannHypothesis`; the bodies are word for word the same, so `HooleyHypothesis` here
and at 04b019a1 agree by unfolding.
`Nat.squarefreePart` is copied verbatim from
`FormalConjecturesForMathlib/Data/Nat/Squarefree.lean` of the same repository.
The theorems stated there with `sorry` are proved in `Hooley.lean`.

Source: https://github.com/google-deepmind/formal-conjectures, commit
04b019a1a11dc6009ab6700eb41f5834be40fc3c. Copied and changed as described above on 29 November 2026.
This file is distributed under the Apache License, Version 2.0; see the LICENSE and NOTICE files.
-/
import Mathlib
import ArtinPrimitiveRoots.Density

open scoped Topology Nat

namespace Nat

/-- `n.squarefreePart` is the unique `a₀ : ℕ` such that `a₀` is squarefree and `n = a₀ * b ^ 2`,
for some `b : ℕ`. At `0` this property is not well defined because `b` must be `0` and `a₀` can be
any squarefree number; we give the junk value `1` at `n = 0` following the convention that the
squarefree part of any square is `1`. -/
def squarefreePart (n : ℕ) : ℕ := n.factorization.prod fun (p e : ℕ) ↦ p ^ (e % 2)

end Nat

namespace ArtinPrimitiveRootsConjecture

/-- `Z` is a Dedekind zeta function of the number field `K`: it is holomorphic away from $s = 1$
and agrees with the Dedekind zeta series of `K` on $\operatorname{Re} s > 1$, where that series
converges. Such a `Z` is uniquely determined on $\mathbb{C} \setminus \{1\}$. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The **Riemann hypothesis for the Dedekind zeta function** $\zeta_K$ of a number field $K$:
every zero of (the analytic continuation of) $\zeta_K$ in the critical strip
$0 < \operatorname{Re} s < 1$ has real part $\frac{1}{2}$. -/
def DedekindZetaRH (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

open Polynomial in
/-- **Hooley's hypothesis** for $a$: the Riemann hypothesis holds for the Dedekind zeta function
of the Kummer field $\mathbb{Q}(\zeta_k, a^{1/k})$, the splitting field of $X^k - a$ over
$\mathbb{Q}$, for every squarefree $k$. This is the hypothesis under which Hooley [Ho67] proved
Artin's conjecture. -/
def HooleyHypothesis (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    letI := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
    DedekindZetaRH (X ^ k - C (a : ℚ)).SplittingField

/-- Let $S(a)$ be the set of primes such that $a$ is a primitive root modulo $p$. -/
abbrev S (a : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = (p-1 : ℕ)}

/--
**Artin's Constant** is defined to be the product
$$\prod_{p\ \text{prime}} \left(1 - \frac{1}{p(p - 1)}\right)$$.
-/
noncomputable def ArtinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1)) : ℝ)

/--
Artin's conjecture on $S(a)$ when $a = b^m$ is a power, where $m$ is odd and maximal,
requires a correction factor to multiply `ArtinConstant` and is given by
$$\prod_{p \mid m} \frac{p(p - 2)}{p^2 - p - 1}.$$
-/
-- Eq. (1.2) of https://arxiv.org/pdf/1112.4816
noncomputable def powCorrectionFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, p * (p - 2 : ℝ) / (p ^ 2 - p - 1)

/--
Artin's conjecture on $S(a)$ when $a = b^m$ is a power, and the squarefree part
of $b_0\equiv 1\pmod{4}$, requires a further correct factor to
`ArtinConstant * powCorrectionFactor m`, which modifies primes which divide
$\gcd(b_0, m)$ and primes which do not divide $m$ separately as
$$ 1 - \prod_{p \mid \gcd(b_0, m)} \frac{1}{2 - p}
  \prod_{p \mid b_0, p\nmid m} \frac{1}{1 + p - p^2}.$$
-/
-- Eq. (1.4) of https://arxiv.org/pdf/1112.4816
noncomputable def entanglementFactor (b : ℕ) (m : ℕ) : ℝ :=
  (1 - (∏ p ∈ (b.squarefreePart.gcd m).primeFactors, 1 / (2 - p : ℝ)) *
    (∏ p ∈ b.squarefreePart.primeFactors \ m.primeFactors, 1 / (1 + p - p ^ 2 : ℝ)))

end ArtinPrimitiveRootsConjecture
