/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Hooley's theorem with every algebraic, combinatorial and sieve piece plugged in.

What remains as hypotheses here is only the analytic input `SplitThetaUpper`, `SplitThetaAsymp`
(discharged in `Hooley.lean` from the port of the explicit-formula argument).
RH is needed only for the Kummer fields with `k ≥ 3`: for `k = 1, 2` it follows from the
one assumed statement of `Upstream.lean` (Dirichlet L-functions do not vanish on `Re s > 1/2`),
see `W/U2Q.lean` and `W/U3FE.lean`.
-/
import ArtinPrimitiveRoots.Main2
import ArtinPrimitiveRoots.W.SPLIT2
import ArtinPrimitiveRoots.W.SQRT1
import ArtinPrimitiveRoots.W.GAL
import ArtinPrimitiveRoots.W.KDISC1
import ArtinPrimitiveRoots.W.DEGASM
import ArtinPrimitiveRoots.W.NOPOW
import ArtinPrimitiveRoots.W.IDX
import ArtinPrimitiveRoots.W.ORD
import ArtinPrimitiveRoots.W.KS2
import ArtinPrimitiveRoots.W.SV2
import ArtinPrimitiveRoots.W.MID2
import ArtinPrimitiveRoots.W.BT3
import ArtinPrimitiveRoots.W.EULIM
import ArtinPrimitiveRoots.W.EUPOS
import ArtinPrimitiveRoots.W.EUID
import ArtinPrimitiveRoots.W.ROOT
import ArtinPrimitiveRoots.W.ABU
import ArtinPrimitiveRoots.W.ABD1
import ArtinPrimitiveRoots.W.U3FE

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace Artin

theorem pieces2 : Pieces2 where
  galois := kummerGalois
  splitting := kummerSplitting
  discBound := kummerDiscBound
  degree := kummerDegreeAssembly notPowInCyclotomic sqrtInCyclotomic
  bridgeUpper := analyticBridgeUpper
  bridgeDensity := analyticBridgeDensity
  indexLemmas := indexLemmas
  orderBound := orderBound
  kummerSieve2 := kummerSieve2
  sieveDensity2 := sieveDensity2
  middle2 := middleFromBT2 weakBrunTitchmarsh
  eulerLimit := eulerLimit
  eulerPos := eulerPos
  eulerPow := eulerPow
  eulerEntangled := eulerEntangled
  densityTranslation := densityTranslation
  rootDecomposition := rootDecomposition
  squarefreePartSpec := squarefreePartSpec

/-- **Hooley's theorem, general form, RH needed only for `k ≥ 3`**, given the analytic input. -/
theorem hooley_of_analytic (hU : SplitThetaUpper) (hA : SplitThetaAsymp)
    {a b s c : ℤ} {h : ℕ} (hab : a = b ^ h) (hh : Odd h) (hb : b = s * c ^ 2)
    (hs : Squarefree s) (hs1 : s ≠ 1) (hnp : ∀ (n : ℤ) (m : ℕ), 2 ≤ m → b ≠ n ^ m)
    (hH : HooleyHypothesisGeThree a) :
    (S a).HasDensity (hooleyDensity h s) {p | p.Prime} :=
  hasDensity_hooleyDensity2 hU hA pieces2 hab hh hb hs hs1 hnp (hooleyHypothesis_of_geThree a hH)

end Artin

#print axioms Artin.pieces2
#print axioms Artin.hooley_of_analytic
