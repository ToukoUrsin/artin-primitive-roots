/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

The functional equation of the completed Dedekind zeta function of every number field, read off
from DedekindZetaZeroFree (Apache-2.0), closes the hypothesis `U3_DedekindFE` of W/U3B.
-/
import ArtinPrimitiveRoots.W.U3B
import DedekindZetaZeroFree.LFunctions.Dedekind.MixedThetaMellinModel
import DedekindZetaZeroFree.Theta.Inversion.MixedPairGlobalSelfDuality

namespace Artin

theorem U3_dedekindFE : U3_DedekindFE := fun K _ _ =>
  ⟨DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K,
   DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair_k K,
   DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual K,
   DedekindZetaZeroFree.Hecke.mixedThetaPair_global_g₀_eq_f₀ K,
   DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K,
   fun s hs => DedekindZetaZeroFree.AbelianQuotient.Theta.hasMellin_mixedThetaPair K hs⟩

/-- The one assumed statement of `Upstream.lean` gives Hooley's hypothesis at `k = 1, 2`: only `k ≥ 3` is needed. -/
theorem hooleyHypothesis_of_geThree (a : ℤ) (h : HooleyHypothesisGeThree a) :
    ArtinPrimitiveRootsConjecture.HooleyHypothesis a :=
  hooleyHypothesis_of_geThree' U3_dedekindFE a h

end Artin

#print axioms Artin.hooleyHypothesis_of_geThree
