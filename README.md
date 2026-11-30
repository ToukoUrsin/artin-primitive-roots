# Artin's primitive root conjecture under Hooley's hypothesis, density form (Lean 4)

Hooley (1967) proved Artin's primitive root conjecture assuming the Riemann hypothesis for the Dedekind
zeta functions of the Kummer fields ℚ(ζ_k, a^{1/k}). This repository formalises that theorem in Lean 4
in density form: for every integer a that is not −1 and not a square, the primes p for which a is a
primitive root mod p have natural density δ(a) within the primes, with δ(a) given by one explicit
formula.

**Status, 30 November 2026.** The build is clean on Lean 4.36.0 and Mathlib fc4f59e5 and there is no
`sorry` (§9). One statement is assumed as an axiom: the Riemann hypothesis for Dirichlet L-functions in
half-plane form. It is a theorem of [lsernau/grh-lean](https://github.com/lsernau/grh-lean); that proof is
not rebuilt or re-checked here (§4).

**What is new here, as far as a search on 30 November 2026 found (§2):**

- `Artin.hooley_density`: one density theorem for every admissible integer a, negative a and odd powers
  included.
- `Artin.hooleyHypothesis_of_geThree`, `Artin.artin_parts_i_geThree`, `Artin.artin_parts_ii_geThree`:
  the hypothesis is needed only for k ≥ 3. This is a small step, and it uses the assumed statement.

**What is not new here:**

- The four statements of google-deepmind/formal-conjectures about Hooley's theorem are proved in this
  repository too, but others proved them first: all four by lefttosolve2/open-math-agents on
  29 November 2026, and part i before that by KitaKen1 (15 October 2026, for a ≥ 2) and by senamakel
  (27 November 2026).
- 27 % of the lines (3,053 of 11,368, the directory `ArtinPrimitiveRoots/Port/`) are a port of
  open-math-agents' proof. They hold the analytic core, on which every theorem here rests (§7).
- There is no error term. Hooley proves N_a(x) = δ(a)·x/log x + O(x log log x / log² x); this repository
  proves only that the density is δ(a) (§5).

## Provenance

The Lean code in this repository was written by AI agents (Anthropic's Claude) working under the direction of
Touko Ursin, and checked before release by a separate agent that had no part in writing it. The Lean kernel checks
every proof; no human mathematician has refereed the statements or this write-up. Corrections are welcome as
issues.

## 1. The main theorem

Let a be an integer, a = b^h with h odd, b = s·c² not a perfect power, s squarefree, s ≠ 1. Every
integer a that is not −1 and not a square can be written in this form (`Artin.rootDecomposition`;
it proves that such b, h, s, c exist, not that they are unique). Assume the Riemann hypothesis for the
Dedekind zeta function of ℚ(ζ_k, a^{1/k}) for every squarefree k ≥ 3. Then the primes p for which a is a
primitive root mod p have natural density, within the primes,

    δ(a) = ∏_q (1 − g(q)) · (1 − [s ≡ 1 mod 4] · ∏_{q | s} (−g(q) / (1 − g(q)))),   g(q) = gcd(q, h) / (q(q − 1)),

the first product over all primes q. Also 0 < δ(a) ≤ 5/6 (`Artin.SAN.hooleyDensity_pos`,
`Artin.SAN.hooleyDensity_le`). For h = 1 and s ≢ 1 (mod 4), δ(a) is Artin's constant
∏_q (1 − 1/(q(q − 1))).

Lean statement (`ArtinPrimitiveRoots/Hooley.lean`):

```lean
theorem Artin.hooley_density {a b s c : ℤ} {h : ℕ} (hab : a = b ^ h) (hh : Odd h) (hb : b = s * c ^ 2)
    (hs : Squarefree s) (hs1 : s ≠ 1) (hnp : ∀ (n : ℤ) (m : ℕ), 2 ≤ m → b ≠ n ^ m)
    (hH : HooleyHypothesisGeThree a) :
    (S a).HasDensity (hooleyDensity h s) {p | p.Prime}
```

with these definitions (`Statement.lean`, `Density.lean`, `Interfaces.lean`; the first six are copied from
formal-conjectures, §6):

```lean
abbrev S (a : ℤ) : Set ℕ := {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = (p-1 : ℕ)}
noncomputable abbrev partialDensity (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard
def HasDensity (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)
def IsDedekindZeta (K) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s
def DedekindZetaRH (K) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2
def HooleyHypothesis (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    letI := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
    DedekindZetaRH (X ^ k - C (a : ℚ)).SplittingField
abbrev KummerField (a : ℤ) (k : ℕ) : Type := (X ^ k - C (a : ℚ) : ℚ[X]).SplittingField
def HooleyHypothesisGeThree (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k → 3 ≤ k → DedekindZetaRH (KummerField a k)
def localFactor (h q : ℕ) : ℝ := (Nat.gcd q h : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
def hooleyDensity (h : ℕ) (s : ℤ) : ℝ :=
  (∏' q : Nat.Primes, (1 - localFactor h q)) *
    (1 - if s ≡ 1 [ZMOD 4] then
      ∏ q ∈ s.natAbs.primeFactors, (-(localFactor h q) / (1 - localFactor h q)) else 0)
```

The reduction to k ≥ 3 (`W/U3FE.lean`, `Hooley.lean`):

```lean
theorem Artin.hooleyHypothesis_of_geThree (a : ℤ) (h : HooleyHypothesisGeThree a) : HooleyHypothesis a
theorem Artin.artin_parts_i_geThree
    (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1) (h : HooleyHypothesisGeThree a) :
    ∃ x > 0, (S a).HasDensity x {p | p.Prime}
theorem Artin.artin_parts_ii_geThree
    (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2) (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
    (ha_0' : ¬a_0 ≡ 1 [ZMOD 4]) (h : HooleyHypothesisGeThree a) :
    (S a).HasDensity ArtinConstant {p | p.Prime}
```

Checks of the new definitions are in `W/SAN.lean`: index 1 ⟺ primitive root; `hooleyDensity 1 2` is
Artin's constant; `hooleyDensity 1 5` is 20/19 times Artin's constant; 0 < δ ≤ 5/6; the degrees of
ℚ(ζ_k, a^{1/k}) for k ≤ 2; `HooleyHypothesis a → HooleyHypothesisGeThree a`.

## 2. Earlier work, and what is first

State of a search on 30 November 2026 (GitHub repositories and code search, formal-conjectures pull
requests, web search; the commit log of open-math-agents was read again up to 03:36 UTC). Lean Zulip and
X are poorly indexed and private work cannot be seen, so "first" below means "nothing earlier was found".

| who | what | when (UTC) | licence |
|---|---|---|---|
| [KitaKen1/simultaneous-primitive-roots](https://github.com/KitaKen1/simultaneous-primitive-roots) | formal-conjectures part i for every a ≥ 2, from `HooleyHypothesis` | 15 Oct 2026 (commit c4775966) | Apache-2.0 |
| [senamakel/conjectures-lean](https://github.com/senamakel/conjectures-lean), `conjectures/artin-grh` | formal-conjectures part i, every a | 27 Nov 2026 (f34a5482) | GPL-3.0 |
| senamakel/conjectures-lean, `conjectures/abelian-erh` | the Riemann hypothesis for the zeta function of every abelian number field, from the Riemann hypothesis for Dirichlet L-functions | 27 Nov 2026 | GPL-3.0 |
| [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) | all four formal-conjectures statements: part ii (776deff8, 29 Nov 00:36), the two variants (0a08b3da, 5ed4b259, 29 Nov 06:59 and 07:03), part i (f9b050ed, 29 Nov 11:03) | 29 Nov 2026 | Apache-2.0 |
| [vincentkoc/solved-conjectures](https://github.com/vincentkoc/solved-conjectures) | uses `HooleyHypothesis 2` and open-math-agents' proof for a result on Cunningham chains; no new theorem on Artin's conjecture | 27 Nov 2026 | MIT |
| [cadamcat/artin-primitive-roots-lean4](https://github.com/cadamcat/artin-primitive-roots-lean4) | a different theorem: infinitely many primes, no hypothesis, no density | 9–15 Oct 2026 | Apache-2.0 |

So, for the theorems of this repository:

- `conditional_artin_primitive_roots_parts_i`, `_parts_ii`, `_variant_not_modeq_one`,
  `_variant_modeq_one`: **not first.** open-math-agents proved all four on 29 November 2026; part i was
  proved by KitaKen1 for a ≥ 2 on 15 October and by senamakel for every a on 27 November.
- `hooley_density`: **first, as far as found.** No public proof was found for its two cases outside the
  formal-conjectures statements: a not a perfect power with squarefree part ≡ 1 mod 4 (a = 5, 13, −3, −7,
  …; the formal-conjectures variant with entanglement needs a ∈ ℕ and an exponent m > 1), and negative
  odd powers (a = −8, −27, …).
- `hooleyHypothesis_of_geThree`, `artin_parts_i_geThree`, `artin_parts_ii_geThree`: **first as stated, as
  far as found**, but a small step. What they need is the Riemann hypothesis for ζ and for the zeta
  function of ℚ(√a). That is a special case of what senamakel's `abelian-erh` derives from the Riemann
  hypothesis for Dirichlet L-functions. It is proved here separately (§7), without code from that
  repository.

## 3. The four formal-conjectures statements

They are proved in `ArtinPrimitiveRoots/Hooley.lean` with their hypothesis `HooleyHypothesis a` unchanged,
as corollaries of the route of §7, and use only Lean's three standard axioms. As §2 says, they were proved
earlier by others.

```lean
theorem Artin.conditional_artin_primitive_roots_parts_i
    (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1) (h : HooleyHypothesis a) :
    ∃ x > 0, (S a).HasDensity x {p | p.Prime}
theorem Artin.conditional_artin_primitive_roots_parts_ii
    (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2) (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
    (ha_0' : ¬a_0 ≡ 1 [ZMOD 4]) (h : HooleyHypothesis a) :
    (S a).HasDensity ArtinConstant {p | p.Prime}
theorem Artin.conditional_artin_primitive_roots_variant_not_modeq_one
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m) (hm₂ : Odd m)
    (hb' : ¬ b.squarefreePart ≡ 1 [MOD 4]) (h : HooleyHypothesis a) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime}
theorem Artin.conditional_artin_primitive_roots_variant_modeq_one
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m) (hm₂ : Odd m)
    (hb' : b.squarefreePart ≡ 1 [MOD 4]) (h : HooleyHypothesis a) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m * entanglementFactor b m) {p | p.Prime}
```

## 4. What is assumed

`ArtinPrimitiveRoots/Upstream.lean` is the only file with an `axiom`, and it has one:

```lean
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

axiom LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf
```

| theorem | axioms |
|---|---|
| the four formal-conjectures statements (hypothesis `HooleyHypothesis a`) | `propext`, `Classical.choice`, `Quot.sound` |
| `hooley_density`, `artin_parts_i_geThree`, `artin_parts_ii_geThree`, `hooleyHypothesis_of_geThree` (hypothesis only for k ≥ 3) | the same three and `LFunction_ne_zero_of_half_lt_re` |

What the axiom is, and what trusting it means:

- It is the theorem of the same name in lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`grh/src/Main.lean`; the definition is in
  `grh/src/Statements.lean`). The proof there is Levent Alpöge's, with Claude. The README of that
  repository says the proof uses only `propext`, `Classical.choice` and `Quot.sound`.
- **That proof was not built or checked for this repository.** The theorems of the second row are
  therefore proved relative to it.
- **The versions differ.** grh-lean proves the theorem on Lean 4.35.0 and Mathlib 56a00585
  (13 October 2026). Here the statement is declared again on Lean 4.36.0 and Mathlib fc4f59e5
  (16 November 2026). The text of the definition and of the statement is the same as upstream. Between
  the two Mathlib commits, the files that define `DirichletCharacter.LFunction` and state its basic
  properties (`NumberTheory/LSeries/DirichletContinuation.lean`, `LSeries/ZMod.lean`,
  `LSeries/HurwitzZetaEven.lean`, `DirichletCharacter/Basic.lean`, `MulChar/Basic.lean`) change only in
  proofs and by added lemmas; no definition in them changes. The comparison was made on source text. It
  was not made on elaborated terms, and files deeper in Mathlib were not compared.
- The axiom is used for two fields only, ℚ and ℚ(√a): for ζ, and for L(s, χ) with χ the quadratic
  character (a / ·) modulo 4|a| (`W/U2Q.lean`). It removes k = 1, 2 from Hooley's hypothesis. The
  reflection to 0 < Re s < 1/2, which `DedekindZetaRH` also asks for, uses the functional equation of ζ_K
  from AxiomMath/DedekindZetaZeroFree, which is proved there and compiled here as a dependency.
- Nothing here uses AxiomMath/erh-totally-real, so nothing here rests on the three theorems from the
  literature which that repository assumes as axioms.

Hooley's hypothesis for k ≥ 3 stays a hypothesis. For k ≥ 3 the field ℚ(ζ_k, a^{1/k}) is in general not
abelian over ℚ, and its zeta function has factors that are not Dirichlet L-functions (the smallest case
is ζ of ℚ(∛2) divided by ζ), so the assumed statement does not reach it. This remark is not formalised.

## 5. Compared with Hooley's paper

C. Hooley, *On Artin's conjecture*, J. reine angew. Math. 225 (1967), 209–220.

| | paper | here |
|---|---|---|
| a | an integer, not −1, not a square | the same |
| hypothesis | the Riemann hypothesis for ζ of ℚ(ζ_k, a^{1/k}), all squarefree k | the same in the four formal-conjectures statements; only k ≥ 3 in `hooley_density`, given the axiom of §4 |
| constant | δ(a), with a case split on the discriminant of ℚ(√a) | the same number, written with the squarefree part s of b |
| conclusion | N_a(x) = δ(a)·x/log x + O(x log log x / log² x) | natural density δ(a) within the primes: **weaker, no error term** |

The equality of the constants was checked on paper against the statements of Hooley's theorem in Moree's
survey (arXiv:math/0412262, eqs. (9), (10)) and in Lenstra–Moree–Stevenhagen (arXiv:1112.4816,
eqs. (1.2)–(1.4)), not against the 1967 paper itself, and not in Lean. In Lean, the Euler-product
identities that turn `hooleyDensity` into the constants of the four formal-conjectures statements are
proved in `W/EUID.lean`.

## 6. Relation to formal-conjectures

formal-conjectures is not a dependency. `Statement.lean` and `Density.lean` copy its definitions from
commit 04b019a1 (the headers of the two files say what was changed), and the four theorems are proved
against these copies on Mathlib fc4f59e5. formal-conjectures has since renamed `IsDedekindZeta` and
`DedekindZetaRH` to `ERH.IsDedekindZeta` and `ERH.ExtendedRiemannHypothesis`; the bodies are the same word
for word. The proofs have not been compiled inside formal-conjectures, so they cannot be submitted there
as they are.

## 7. Proof route

index_p(a) = (p − 1)/ord_p(a), and k | index_p(a) ⟺ p splits completely in ℚ(ζ_k, a^{1/k})
(`W/SPLIT2`, `W/IDX`).

| step | files | origin |
|---|---|---|
| ζ_K under the Riemann hypothesis: explicit formula, prime ideal theorem, and for θ_split(N) = Σ_{p < N split in K} log p a uniform bound n_K·θ_split(N) ≤ (8/3)N + C√N log²N (log\|d_K\| + n_K) | `Port/`, `W/STU`, `W/STA1`, `W/STA1A` | `Port/`: port of open-math-agents; `W/STA1A`: three lemmas from the same file |
| split primes of ℚ(ζ_k, a^{1/k}): density 1/n_k and a uniform upper bound; discriminant bound | `W/ABD1`, `W/ABU`, `W/KDISC1` | written here; the proof of `kummerDiscBound` follows four lemmas of open-math-agents |
| degree n_k = kφ(k)/(gcd(k,h)·ε), with the entanglement ε | `W/DEGASM`, `W/NOPOW`, `W/SQRT1`, `W/GAL` | written here |
| small k: inclusion–exclusion; large k: order argument | `W/SV2`, `W/KS2`, `W/ORD` | written here |
| middle range: Brun–Titchmarsh by Selberg's sieve | `W/BT3`, `W/MID2` | written here |
| Euler product, positivity, the formal-conjectures constants | `W/EULIM`, `W/EUPOS`, `W/EUID`, `W/ROOT` | written here |
| k ≤ 2 from the axiom: Euler product of ζ_K, ζ of ℚ(√a) = ζ·L(χ) up to finitely many Euler factors, identity theorem, reflection | `W/U2A`–`W/U2D`, `W/U2Q`, `W/U3B`, `W/U3FE` | written here; Gamma factors in `W/U3B` from DedekindZetaZeroFree |
| composition | `Main.lean`, `Main2.lean`, `Final.lean`, `Hooley.lean` | written here |

`Interfaces.lean` and `Interfaces2.lean` state each step as a `Prop`; the files in `W/` prove them.

**The port.** `Port/Base`, `R0`, `L0`, `H0a`, `H0b`, `H0c`, `A0` (3,053 lines) are a port of part of
`proofs/ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i.lean` of
open-math-agents (commit f9b050ed) to this toolchain, with the completed zeta function re-based on
DedekindZetaZeroFree in `Port/R0.lean`. Almost all of their lines are open-math-agents' lines. Every file
with material from another project says so in its header; `NOTICE` lists them all.

## 8. Known rough edges

- `Port/` keeps the machine-generated lemma names of its source (`qkg`, `qkb`, …) and sets
  `maxHeartbeats 1600000` in five files.
- The build prints deprecation and linter warnings (§9). None affects correctness.
- The file names in `W/` are short codes, not descriptions.

## 9. Building and checking

Lean 4.36.0 (`lean-toolchain`), Mathlib fc4f59e5 and DedekindZetaZeroFree 15f9d0d3 (`lakefile.toml`,
`lake-manifest.json`).

    lake exe cache get
    LEAN_NUM_THREADS=3 lake build

`lake exe cache get` fetches Mathlib's compiled files. `lake build` compiles the part of
DedekindZetaZeroFree that is imported, from source, and then the 63 modules of this repository.
`LEAN_NUM_THREADS=3` keeps the build within 8 GiB of memory; it is not needed on a larger machine.

Result of a clean build of this tree on 30 November 2026 (all dependencies fetched fresh, Mathlib's
compiled files from its cache, 4 cores, 8 GiB):

    Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
    Lake version 5.0.0-src+611c117 (Lean version 4.36.0)
    Build completed successfully (18469 jobs).

No error and no `declaration uses 'sorry'`. `lake exe cache get` took 2 min 23 s and `lake build`
14 min 18 s. The build prints 298 warnings, 206 of them from files of this repository: deprecated lemma
names, linter notes, and the note that Mathlib is designed for the module system.

`Hooley.lean` and `W/U3FE.lean` end with `#print axioms`. The build printed:

    'Artin.hooley_density' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
    'Artin.hooleyHypothesis_of_geThree' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
    'Artin.artin_parts_i_geThree' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
    'Artin.artin_parts_ii_geThree' depends on axioms: [LFunction_ne_zero_of_half_lt_re, propext, Classical.choice, Quot.sound]
    'Artin.conditional_artin_primitive_roots_parts_i' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Artin.conditional_artin_primitive_roots_parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Artin.conditional_artin_primitive_roots_variant_not_modeq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Artin.conditional_artin_primitive_roots_variant_modeq_one' depends on axioms: [propext, Classical.choice, Quot.sound]

(Lean breaks the longer lists over several lines; they are joined here.) Also on the three standard axioms
only: `Artin.rootDecomposition`, `Artin.SAN.hooleyDensity_pos`, `Artin.SAN.hooleyDensity_le`.

After `import ArtinPrimitiveRoots` the only axioms in the whole environment are those of Lean's core
(`propext`, `Classical.choice`, `Quot.sound`, `sorryAx` and the compiler's constants) and
`LFunction_ne_zero_of_half_lt_re`. Mathlib and DedekindZetaZeroFree add none.

## 10. Licence and credits

Apache License 2.0; see `LICENSE` and `NOTICE`. This repository contains material from, and thanks:

- lefttosolve2/open-math-agents (Apache-2.0; Copyright 2026 Guillaume Baud and the Left to Solve
  contributors; the proof file by the GitHub account parker-spec): the analytic core, `Port/`, and
  lemmas in `W/STA1A.lean` and `W/KDISC1.lean`. The header of that file credits
  AxiomMath/DedekindZetaZeroFree, LeanPool/lean-pool, senamakel, aliuyar1234, pyaf,
  PrimeNumberTheoremAnd, artin-grh, The FLT Project and Imperial College London; these credits are kept
  in the header of each file derived from it.
- lsernau/grh-lean (Apache-2.0; Copyright 2026 Anthropic, PBC; the proof is Levent Alpöge's, with
  Claude): the assumed statement.
- google-deepmind/formal-conjectures (Apache-2.0; Copyright 2025 The Formal Conjectures Authors): the
  definitions and the four statements.
- AxiomMath/DedekindZetaZeroFree (Apache-2.0; Dean Cureton, Jesse Thorner, AxiomProver, Axiom Math): the
  functional equation of ζ_K, used as a dependency, and the Gamma factors in `W/U3B.lean`.
- Mathlib and Lean 4 (Apache-2.0).

No code was taken from senamakel/conjectures-lean, which is GPL-3.0.
