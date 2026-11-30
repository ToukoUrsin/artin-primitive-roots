/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

THE ONE ASSUMED STATEMENT OF THIS PROJECT.

The definition `DirichletLNonvanishingRightOfHalf` and the statement (name, type and docstring) of
`LFunction_ne_zero_of_half_lt_re` are copied from lsernau/grh-lean
(https://github.com/lsernau/grh-lean), commit 72fead102f663d5c7a407964a13dc0cf9d977207, files
`grh/src/Statements.lean` and `grh/src/Main.lean`; Copyright 2026 Anthropic, PBC, Apache
License 2.0. The proof there is Levent Alpöge's, with Claude (see NOTICE).

Changed here on 30 November 2026: only this one definition and this one statement are kept, and
the statement is declared as an axiom. Upstream it is a theorem, proved with Lean 4.35.0 and
Mathlib 56a00585; here it is declared again over this project's Lean 4.36.0 and Mathlib fc4f59e5.
This project does not rebuild or re-check the upstream proof.
-/
import Mathlib

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- **The Generalized Riemann Hypothesis, half-plane form.** For every Dirichlet character χ,
L(s, χ) ≠ 0 when re s > 1/2, except at s = 1 for the trivial character, where nothing
is stated. -/
axiom LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf
