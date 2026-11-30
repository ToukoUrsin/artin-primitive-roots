/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

STA1: `Artin.splitThetaAsymp : SplitThetaAsymp` from the prime ideal theorem under RH (`OMA.A0.qkb`, Port/A0).
-/
import ArtinPrimitiveRoots.W.STA1A
import ArtinPrimitiveRoots.Port.A0

namespace Artin

theorem splitThetaAsymp : SplitThetaAsymp := by
  intro K _ _ _ hRH
  exact STA1_main K (OMA.A0.qkb K hRH)

end Artin

#print axioms Artin.splitThetaAsymp
