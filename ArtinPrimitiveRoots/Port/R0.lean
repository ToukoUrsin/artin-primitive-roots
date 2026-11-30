/-
This file is derived from the file
`proofs/ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i.lean` of
lefttosolve2/open-math-agents (https://github.com/lefttosolve2/open-math-agents), commit
f9b050eddd58ec2f77247bd1d093f3dc21da250b (29 November 2026, GitHub account parker-spec),
Apache License 2.0, Copyright 2026 Guillaume Baud and the Left to Solve contributors.
The header of that file carries the following notices, kept here unchanged:

  # Dedekind zeta bounds for the Artin tail

  Adapted under Apache-2.0 from AxiomMath/DedekindZetaZeroFree at
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4 and LeanPool/lean-pool at
  68aa6ee63d20ad76bcc15f595adfc72949991f06. Port from the ERH H1 reference.
  Includes Kummer degree positivity and tail components adapted under Apache-2.0
  from @senamakel (parts.i.R1.H2/H3/H4), @aliuyar1234, @pyaf (parts.ii.R1), PrimeNumberTheoremAnd, and artin-grh.
  Copyright (c) 2026 The FLT Project. All rights reserved.
  Authors: The FLT Project
  Copyright (c) 2026 Imperial College London. All rights reserved.

Part used: namespace `OMA.R0`. The theta pair for the completed Dedekind zeta function is taken
from the dependency AxiomMath/DedekindZetaZeroFree (Apache License 2.0) instead of the copy inlined in
that file.
Changes, made on 29 and 30 November 2026: ported to Lean 4.36.0 and Mathlib fc4f59e5, and split into
the files of this directory; proofs were repaired where the port required it.
Changes Copyright 2026 Touko Ursin. This file is released under the Apache
License, Version 2.0; see the LICENSE and NOTICE files.
-/
import ArtinPrimitiveRoots.Port.Base
import DedekindZetaZeroFree.LFunctions.Dedekind.MixedThetaMellinModel
import DedekindZetaZeroFree.Theta.Inversion.MixedPairGlobalSelfDuality

namespace Z0.AbelianQuotient.T0
open NumberField NumberField.InfinitePlace NumberField.Units

noncomputable def qkt (K:Type) [Field K] [NumberField K]:ℝ :=
 (2:ℝ)^(nrRealPlaces K+nrComplexPlaces K)*regulator K /
  (torsionOrder K:ℝ)

noncomputable abbrev ve (K:Type) [Field K] [NumberField K]:WeakFEPair ℂ :=
 DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K

noncomputable abbrev zetaGammaFactor (K:Type) [Field K] [NumberField K] (s:ℂ):ℂ :=
 DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s

lemma ve_f₀ (K:Type) [Field K] [NumberField K] :
  (ve K).f₀=(qkt K:ℂ)*(Fintype.card (ClassGroup (𝓞 K)):ℂ):=rfl

lemma qko (K:Type) [Field K] [NumberField K] {s:ℂ} (hs:1 < s.re) :
   HasMellin (fun t:ℝ=>(ve K).f t-(ve K).f₀)
     s (zetaGammaFactor K s*NumberField.dedekindZeta K s) :=
 DedekindZetaZeroFree.AbelianQuotient.Theta.hasMellin_mixedThetaPair K hs
end Z0.AbelianQuotient.T0

namespace Z0.Hecke
lemma qh1 (F:Type) [Field F] [NumberField F]:(Z0.AbelianQuotient.T0.ve F).g = (Z0.AbelianQuotient.T0.ve F).f :=
 DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual F
end Z0.Hecke

namespace OMA.R0
open Complex Filter NumberField NumberField.InfinitePlace Set MeasureTheory Asymptotics
open scoped Topology NumberField
variable (K:Type*) [Field K] [NumberField K]
noncomputable def vm (s:ℂ):ℂ :=
 exp (s*(Real.log (discr K).natAbs/2:ℝ)) *
  Gammaℝ s^nrRealPlaces K*Gammaℂ s^nrComplexPlaces K
lemma qce {s:ℂ} (hs:0 < s.re):vm K s≠0:=by
 have hR:=Gammaℝ_ne_zero_of_re_pos hs
 have hC:Gammaℂ s≠0:=by
  rw [<- Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero hR (Gammaℝ_ne_zero_of_re_pos (by simp;linarith))
 exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ hR)) (pow_ne_zero _ hC)
lemma qdj:Differentiable ℂ (fun s=>(vm K s)⁻¹):=by
 simp only [vm,mul_inv,<- inv_pow,<- Complex.exp_neg]
 exact ((by fun_prop:Differentiable ℂ
  (fun s:ℂ=>exp (-(s*(Real.log (discr K).natAbs/2:ℝ))))).mul
   (differentiable_Gammaℝ_inv.pow _)).mul (differentiable_Gammaℂ_inv.pow _)
structure EntireCompletion where
 xi:ℂ->ℂ
 entire:Differentiable ℂ xi
 reflect (s:ℂ):xi (1-s)=xi s
 series (s:ℂ) (hs:1 < s.re) :
  xi s=s*(s-1)*(vm K s*dedekindZeta K s)
lemma EntireCompletion.agrees (X:EntireCompletion K) {Z:ℂ->ℂ} (hZ:ERH.IsDedekindZeta K Z):EqOn (fun s=>s*(s-1)*Z s) (fun s=>(vm K s)⁻¹*X.xi s) {1}ᶜ:=by
 have hL:AnalyticOnNhd ℂ (fun s=>s*(s-1)*Z s) ({1}ᶜ:Set ℂ) :=
   (analyticOnNhd_id.mul (analyticOnNhd_id.sub analyticOnNhd_const)).mul
     (hZ.1.analyticOnNhd isOpen_compl_singleton)
 have hR:=((qdj K).mul X.entire).differentiableOn
     (s:=({1}ᶜ:Set ℂ)) |>.analyticOnNhd isOpen_compl_singleton
 apply hL.eqOn_of_preconnected_of_eventuallyEq hR
   (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
   (show (2:ℂ)∈({1}ᶜ:Set ℂ) by norm_num)
 filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
   (show (2:ℂ) ∈ {z:ℂ | (1:ℝ) < z.re} by change (1:ℝ) < (2:ℂ).re; norm_num)] with s hs
 change _=(vm K s)⁻¹*X.xi s
 rw [X.series s hs,hZ.2 s hs]
 field_simp [qce K (zero_lt_one.trans hs)]
lemma EntireCompletion.eq_completed (X:EntireCompletion K) {Z:ℂ->ℂ} (hZ:ERH.IsDedekindZeta K Z) {s:ℂ} (hpos:0 < s.re) (hs:s≠1):X.xi s=s*(s-1)*vm K s*Z s:=by
 have he:=X.agrees K hZ (show s∈({1}ᶜ:Set ℂ) from hs)
 dsimp only at he
 field_simp [qce K hpos] at he
 linear_combination -he
lemma EntireCompletion.functional_equation (X:EntireCompletion K) {Z:ℂ->ℂ} (hZ:ERH.IsDedekindZeta K Z) {s:ℂ} (hs:0 < s.re) (hs':s.re < 1):vm K (1-s)*Z (1-s)=vm K s*Z s:=by
 have ht:0 < (1-s).re:=by simp;linarith
 have ht':(1-s).re < 1:=by simp;linarith
 have hs1:s≠1:=fun h=>by simp [h] at hs'
 have ht1:1-s≠1:=fun h=>by simp [h] at ht'
 have he:=X.reflect s
 rw [X.eq_completed K hZ ht ht1,X.eq_completed K hZ hs hs1] at he
 apply mul_left_cancel₀ (mul_ne_zero (ne_zero_of_re_pos hs) (sub_ne_zero.mpr hs1) :
  s*(s-1)≠0)
 linear_combination he
end OMA.R0
namespace OMA.R0
open Complex MeasureTheory NumberField NumberField.InfinitePlace Set
open scoped Topology NumberField nonZeroDivisors
open Z0.AbelianQuotient Z0.AbelianQuotient.T0
variable (K:Type) [Field K] [NumberField K]
lemma qpe (s:ℂ):zetaGammaFactor K s=vm K s:=by
 have hD:0 < ((discr K).natAbs:ℝ):=by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 have hd:((|discr K|:ℤ):ℂ)=(((discr K).natAbs:ℝ):ℂ):=by
   calc
     ((|discr K|:ℤ):ℂ)=(((discr K).natAbs:ℤ):ℂ) :=
       congrArg (fun n:ℤ=>(n:ℂ)) (Int.natCast_natAbs _).symm
     _=_:=by simp only [Int.cast_natCast,Complex.ofReal_natCast]
 rw [zetaGammaFactor,DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor,vm,hd,
   Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'),<- Complex.ofReal_log hD.le]
 push_cast
 ring_nf
noncomputable def v8:EntireCompletion K:=by
 let P:=ve K
 have hg:P.g=P.f:=Z0.Hecke.qh1 K
 have hsym (s:ℂ):P.symm.Λ₀ s=P.Λ₀ s:=by
   simp only [WeakFEPair.Λ₀,WeakFEPair.f_modif,WeakFEPair.symm,hg,
     show P.ε=1 from rfl,show P.g₀=P.f₀ from rfl,inv_one]
 refine ⟨fun s=>s*(s-1)*P.Λ₀ s+P.f₀,
   ((differentiable_id.mul (differentiable_id.sub_const _)).mul P.differentiable_Λ₀).add_const _,?_,?_⟩
 . intro s
   have he:P.Λ₀ (1-s)=P.Λ₀ s:=by
     simpa only [show P.k=1 from rfl,show P.ε=1 from rfl,ofReal_one,one_smul,hsym]
       using P.functional_equation₀ s
   rw [he]
   ring
 . intro s hs
   have hΛ:P.Λ s=vm K s*dedekindZeta K s:=by
     rw [<- qpe]
     exact (P.hasMellin (s:=s) (by simpa [P] using hs)).2.symm.trans
       (qko K hs).2
   have h₀:s≠0:=ne_zero_of_re_pos (zero_lt_one.trans hs)
   have h₁:1-s≠0:=sub_ne_zero.mpr (fun e=>by simp [<- e] at hs)
   have he:P.Λ₀ s=vm K s*dedekindZeta K s +
       (1/s)*P.f₀+(1/(1-s))*P.f₀:=by
     simpa only [hΛ,show P.k=1 from rfl,show P.ε=1 from rfl,
       show P.g₀=P.f₀ from rfl,ofReal_one,smul_eq_mul] using P.Λ₀_eq s
   rw [he]
   field_simp [h₀,h₁]
   ring
end OMA.R0
