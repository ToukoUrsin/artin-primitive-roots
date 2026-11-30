/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

# Hooley's theorem (1967): Artin's primitive root conjecture under RH for Kummer fields

Final statements.  `hooley_density` is the general density theorem (every integer `a` that is not
`-1` or a square can be written as in its hypotheses, see `W/ROOT.lean`), with RH assumed only for
the fields `ℚ(ζ_k, a^{1/k})`, `k ≥ 3` squarefree; for `k = 1, 2` RH follows from the one
assumed statement of `Upstream.lean` (`W/U2Q.lean`, `W/U3FE.lean`).  The four `conditional_artin_primitive_roots_*` theorems are the
four statements of google-deepmind/formal-conjectures, with their hypothesis `HooleyHypothesis a`
verbatim; they use no axiom beyond Lean's three.
-/
import ArtinPrimitiveRoots.Final
import ArtinPrimitiveRoots.W.STU
import ArtinPrimitiveRoots.W.STA1

open ArtinPrimitiveRootsConjecture

namespace Artin

/-- **Hooley's theorem, general form.**  Let `a = b ^ h` with `h` odd, `b = s c²` not a perfect
power, `s ≠ 1` squarefree.  If RH holds for the Dedekind zeta functions of the Kummer fields
`ℚ(ζ_k, a^{1/k})` for all squarefree `k ≥ 3`, then the set of primes `p` for which `a` is a
primitive root has natural density `hooleyDensity h s` within the primes. -/
theorem hooley_density {a b s c : ℤ} {h : ℕ} (hab : a = b ^ h) (hh : Odd h) (hb : b = s * c ^ 2)
    (hs : Squarefree s) (hs1 : s ≠ 1) (hnp : ∀ (n : ℤ) (m : ℕ), 2 ≤ m → b ≠ n ^ m)
    (hH : HooleyHypothesisGeThree a) :
    (S a).HasDensity (hooleyDensity h s) {p | p.Prime} :=
  hooley_of_analytic splitThetaUpper splitThetaAsymp hab hh hb hs hs1 hnp hH

/-- formal-conjectures `conditional_artin_primitive_roots.parts.i`. -/
theorem conditional_artin_primitive_roots_parts_i
    (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1) (h : HooleyHypothesis a) :
    ∃ x > 0, (S a).HasDensity x {p | p.Prime} :=
  parts_i_of_pieces2 splitThetaUpper splitThetaAsymp pieces2 a ha ha' h

/-- formal-conjectures `conditional_artin_primitive_roots.parts.ii`. -/
theorem conditional_artin_primitive_roots_parts_ii
    (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2)
    (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
    (ha_0' : ¬a_0 ≡ 1 [ZMOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity ArtinConstant {p | p.Prime} :=
  parts_ii_of_pieces2 splitThetaUpper splitThetaAsymp pieces2 a a_0 b ha ha' ha_0 ha_0' h

/-- formal-conjectures
`conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one`. -/
theorem conditional_artin_primitive_roots_variant_not_modeq_one
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : ¬ b.squarefreePart ≡ 1 [MOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime} :=
  variant_not_modEq_one_of_pieces2 splitThetaUpper splitThetaAsymp pieces2 a m b ha hb hm₁ hm₂ hb' h

/-- formal-conjectures
`conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one`. -/
theorem conditional_artin_primitive_roots_variant_modeq_one
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : b.squarefreePart ≡ 1 [MOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime} :=
  variant_modEq_one_of_pieces2 splitThetaUpper splitThetaAsymp pieces2 a m b ha hb hm₁ hm₂ hb' h

/-- Part (i) with RH assumed only for `k ≥ 3` (uses the one assumed statement of `Upstream.lean` for `k ≤ 2`). -/
theorem artin_parts_i_geThree
    (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1) (h : HooleyHypothesisGeThree a) :
    ∃ x > 0, (S a).HasDensity x {p | p.Prime} :=
  conditional_artin_primitive_roots_parts_i a ha ha' (hooleyHypothesis_of_geThree a h)

/-- Part (ii) with RH assumed only for `k ≥ 3`. -/
theorem artin_parts_ii_geThree
    (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2)
    (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
    (ha_0' : ¬a_0 ≡ 1 [ZMOD 4])
    (h : HooleyHypothesisGeThree a) :
    (S a).HasDensity ArtinConstant {p | p.Prime} :=
  conditional_artin_primitive_roots_parts_ii a a_0 b ha ha' ha_0 ha_0'
    (hooleyHypothesis_of_geThree a h)

end Artin

#print axioms Artin.hooley_density
#print axioms Artin.conditional_artin_primitive_roots_parts_i
#print axioms Artin.conditional_artin_primitive_roots_parts_ii
#print axioms Artin.conditional_artin_primitive_roots_variant_not_modeq_one
#print axioms Artin.conditional_artin_primitive_roots_variant_modeq_one
#print axioms Artin.artin_parts_i_geThree
#print axioms Artin.artin_parts_ii_geThree
