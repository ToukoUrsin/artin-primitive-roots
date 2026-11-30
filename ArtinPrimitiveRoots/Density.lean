/-
Verbatim copy (definitions only) of
`FormalConjecturesForMathlib/Data/Set/Density.lean` from
google-deepmind/formal-conjectures (commit 04b019a1), Apache 2.0,
Copyright 2025 The Formal Conjectures Authors.
Only the `module`/`public` keywords were dropped.

Source: https://github.com/google-deepmind/formal-conjectures, commit
04b019a1a11dc6009ab6700eb41f5834be40fc3c. Copied and changed as described above on 29 November 2026.
This file is distributed under the Apache License, Version 2.0; see the LICENSE and NOTICE files.
-/
import Mathlib

open Filter

open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.

When `β = ℕ` this by default defines the natural density of a set
(i.e., relative to all of `ℕ`).
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set
