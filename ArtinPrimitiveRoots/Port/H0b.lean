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

Part used: namespace `OMA.H0`, second part.
Changes, made on 29 and 30 November 2026: ported to Lean 4.36.0 and Mathlib fc4f59e5, and split into
the files of this directory; proofs were repaired where the port required it.
Changes Copyright 2026 Touko Ursin. This file is released under the Apache
License, Version 2.0; see the LICENSE and NOTICE files.
-/
import ArtinPrimitiveRoots.Port.H0a

-- the ported proofs were written for a larger default budget
set_option maxHeartbeats 1600000

noncomputable section
namespace OMA.H0
open Complex Set Metric Filter NumberField
open scoped Topology
variable (K:Type) [Field K] [NumberField K]
lemma ql0 {s:ℂ} (hs:s≠1) (hn:q5 K s≠0):-logDeriv (qes K) s=1/(s-1)-logDeriv (q5 K) s:=by
 have hd:=qba K s
 change -logDeriv (q5 K / fun w:ℂ=>w-1) s=_
 rw [logDeriv_div (g:=fun w:ℂ=>w-1) s hn (sub_ne_zero.mpr hs) hd (differentiableAt_id.sub_const 1)]
 have hl:logDeriv (fun w:ℂ=>w-1) s=1/(s-1) :=
  congrArg (fun v:ℂ=>v/(s-1)) ((hasDerivAt_id s).sub_const 1).deriv
 rw [hl]
 ring
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex MeasureTheory Set
open scoped Real
lemma qnd {z:ℂ} (hz:0 < z.re):‖Gamma z‖<=Real.Gamma z.re:=by
 rw [Gamma_eq_integral hz,GammaIntegral,Real.Gamma_eq_integral hz]
 apply (norm_integral_le_integral_norm _).trans
 apply le_of_eq
 apply setIntegral_congr_fun measurableSet_Ioi
 intro x hx
 dsimp only
 rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
  norm_cpow_eq_rpow_re_of_pos hx]
 simp
lemma qnk (z:ℂ):‖sin z‖<=Real.exp |z.im|:=by
 rw [Complex.sin,norm_div,norm_mul,norm_I,mul_one,Complex.norm_ofNat]
 apply (div_le_iff₀ (by norm_num:(0:ℝ) < 2)).mpr
 apply (norm_sub_le ..).trans
 simp only [norm_exp,mul_I_re,neg_im,neg_neg]
 linarith [Real.exp_le_exp.mpr (le_abs_self z.im),
  Real.exp_le_exp.mpr (neg_le_abs z.im)]
lemma qlw:∃ C:ℝ,1<=C/\∀ z:ℂ,-(1/2:ℝ)<=z.re->z.re<=7/2 → 1<=|z.im|->‖(Gamma z)⁻¹‖<=C*Real.exp (Real.pi*|z.im|):=by
 obtain ⟨B,hB⟩:=(isCompact_Icc (a:=(1:ℝ)) (b:=6)).exists_bound_of_continuousOn
  (Real.differentiableOn_Gamma_Ioi.continuousOn.mono (by intro x hx;exact lt_of_lt_of_le zero_lt_one hx.1))
 refine ⟨max 1 B,le_max_left ..,?_⟩
 intro z ha hb ht
 have hstep (k:ℕ):‖Gamma ((k:ℂ)-z)‖<=‖Gamma ((k+1:ℂ)-z)‖:=by
  have hk:1<=‖(k:ℂ)-z‖:=ht.trans (by simpa using abs_im_le_norm ((k:ℂ)-z))
  have hn:(k:ℂ)-z≠0:=norm_ne_zero_iff.mp (by linarith)
  rw [show (k+1:ℂ)-z=((k:ℂ)-z)+1 by ring,Gamma_add_one _ hn,norm_mul]
  simpa using mul_le_mul_of_nonneg_right hk (norm_nonneg (Gamma ((k:ℂ)-z)))
 have hj:‖Gamma (1-z)‖<=‖Gamma (5-z)‖:=by
  have h1:=hstep 1
  have h2:=hstep 2
  have h3:=hstep 3
  have h4:=hstep 4
  norm_num at h1 h2 h3 h4
  exact h1.trans (h2.trans (h3.trans h4))
 have hr:(5-z).re∈Icc (1:ℝ) 6:=by simp only [sub_re,re_ofNat,mem_Icc];constructor <;> linarith
 have hg:=(qnd (z:=5-z) (by linarith [hr.1])).trans
  ((le_abs_self _).trans (hB _ hr))
 have hπ:(Real.pi:ℂ)≠0:=ofReal_ne_zero.mpr Real.pi_ne_zero
 have hs:sin (Real.pi*z)≠0:=by
  rw [Complex.sin_ne_zero_iff]
  intro k he
  have hi:=congrArg Complex.im he
  simp at hi
  norm_num [hi] at ht
 have he:=Complex.Gamma_mul_Gamma_one_sub z
 have hn:=(mul_ne_zero_iff.mp (he ▸ div_ne_zero hπ hs)).1
 have hi:(Gamma z)⁻¹=Gamma (1-z)*sin (Real.pi*z)/Real.pi:=by
  have he':=(eq_div_iff hs).mp he
  field_simp [hπ,hn]
  rw [mul_comm (Real.pi:ℂ) z] at he'
  linear_combination -he'
 have hsin:=qnk (Real.pi*z)
 simp [abs_mul,abs_of_pos Real.pi_pos] at hsin
 rw [hi,norm_div,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le]
 exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
  (mul_le_mul (hj.trans (hg.trans (le_max_right ..))) hsin (norm_nonneg _) (by positivity))
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex Filter Asymptotics Set NumberField NumberField.InfinitePlace
open OMA.R0 Z0.AbelianQuotient.T0
open scoped Topology
private def StripGrowth (f:ℂ->ℂ):Prop :=
 ∃ A:ℝ,0<=A/\∀ z:ℂ,-(1/2:ℝ)<=z.re->z.re<=7/2->2<=|z.im| →
  ‖f z‖<=Real.exp (A*(1+|z.im|))
private lemma StripGrowth.bounded {f:ℂ->ℂ} (C:ℝ) (h:∀ z:ℂ,-(1/2:ℝ)<=z.re->z.re<=7/2->2<=|z.im|->‖f z‖<=C):StripGrowth f:=by
 refine ⟨|C|,abs_nonneg _,fun z ha hb ht=>(h _ ha hb ht).trans ?_⟩
 linarith [Real.add_one_le_exp (|C| *(1+|z.im|)),le_abs_self C,mul_nonneg (abs_nonneg C) (abs_nonneg z.im)]
private lemma StripGrowth.mul {f g:ℂ->ℂ} (hf:StripGrowth f) (hg:StripGrowth g):StripGrowth (fun z=>f z*g z):=by
 obtain ⟨A,hA,hf⟩:=hf
 obtain ⟨B,hB,hg⟩:=hg
 refine ⟨A+B,by positivity,fun z ha hb ht=>?_⟩
 rw [norm_mul,add_mul,Real.exp_add]
 exact mul_le_mul (hf _ ha hb ht) (hg _ ha hb ht) (norm_nonneg _) (Real.exp_pos _).le
private lemma StripGrowth.add {f g:ℂ->ℂ} (hf:StripGrowth f) (hg:StripGrowth g):StripGrowth (fun z=>f z+g z):=by
 obtain ⟨A,hA,hf⟩:=hf
 obtain ⟨B,hB,hg⟩:=hg
 refine ⟨max A B+1,by positivity,fun z ha hb ht=>?_⟩
 let u:=1+|z.im|
 have hu:1<=u:=by dsimp [u];linarith
 have he:2<=Real.exp u:=by linarith [Real.add_one_le_exp u]
 change _<=Real.exp ((max A B+1)*u)
 rw [add_mul,one_mul,Real.exp_add]
 apply (norm_add_le ..).trans
 have h1:=(hf _ ha hb ht).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
  (le_max_left A B) (by linarith:0<=u)))
 have h2:=(hg _ ha hb ht).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
  (le_max_right A B) (by linarith:0<=u)))
 linarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (max A B*u)).le]
private lemma StripGrowth.pow {f:ℂ->ℂ} (hf:StripGrowth f) (n:ℕ):StripGrowth (fun z=>f z^n):=by
 induction n with
 | zero=>apply StripGrowth.bounded 1;simp
 | succ n ih=>simpa only [pow_succ] using ih.mul hf
lemma qlb (j:ℝ) (hj:j∈Icc (0:ℝ) 1):StripGrowth (fun z=>(Gammaℝ (z+j))⁻¹):=by
 obtain ⟨C,hC,h⟩:=qlw
 let D:=Real.pi^(3:ℝ)*C
 have hD:0<=D:=by dsimp [D];positivity
 refine ⟨D+Real.pi,by positivity,fun z ha hb ht=>?_⟩
 let w:=z+(j:ℂ)
 have hr:-(1/2:ℝ)<=w.re/\w.re<=9/2:=by
   simp only [w,add_re,ofReal_re];constructor <;> linarith [hj.1,hj.2]
 have hi:w.im=z.im:=by simp [w]
 have hh:=h (w/2) (by rw [div_ofNat_re];linarith [hr.1])
   (by rw [div_ofNat_re];linarith [hr.2])
   (by rw [div_ofNat_im,hi,abs_div,abs_of_pos (by norm_num:0 < (2:ℝ))];linarith)
 change ‖(Gammaℝ w)⁻¹‖<=_
 rw [Gammaℝ_def,mul_inv_rev,norm_mul,norm_inv,norm_inv,
   norm_cpow_eq_rpow_re_of_pos Real.pi_pos,div_ofNat_re,neg_re,
   neg_div,Real.rpow_neg Real.pi_pos.le,inv_inv]
 rw [norm_inv,div_ofNat_im,hi,abs_div,abs_of_pos (by norm_num:0 < (2:ℝ))] at hh
 calc
   _<=(C*Real.exp (Real.pi*(|z.im|/2)))*Real.pi^(3:ℝ):=by
     gcongr
     . linarith [Real.pi_gt_three]
     . linarith [hr.2]
   _=D*Real.exp (Real.pi*(|z.im|/2)):=by ring
   _<=Real.exp (D*(1+|z.im|))*Real.exp (Real.pi*(1+|z.im|)):=by
     gcongr
     . linarith [Real.add_one_le_exp (D*(1+|z.im|)),mul_nonneg hD (abs_nonneg z.im)]
     . linarith
   _=_:=by rw [<- Real.exp_add,add_mul]
lemma qkk (K:Type) [Field K] [NumberField K]:StripGrowth (q5 K):=by
 let P:=ve K
 obtain ⟨M,hM⟩:=qkz P (-(1/2)) (7/2)
 have hL:StripGrowth P.Λ₀:=StripGrowth.bounded M (fun z ha hb _=>hM z ha hb)
 have hconst (a:ℂ):StripGrowth (fun _=>a):=StripGrowth.bounded ‖a‖ (by simp)
 have hid:StripGrowth (fun z=>z):=by
  refine ⟨4,by norm_num,fun z ha hb ht=>(norm_le_abs_re_add_abs_im _).trans ?_⟩
  have h:|z.re|<=4:=abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [Real.add_one_le_exp (4*(1+|z.im|))]
 have hxi:StripGrowth (v8 K).xi:=by
  have e:(v8 K).xi=fun s=>s*(s-1)*P.Λ₀ s+P.f₀:=rfl
  rw [e]
  simpa only [sub_eq_add_neg] using ((hid.mul (hid.add (hconst (-1)))).mul hL).add (hconst P.f₀)
 let d:=Real.log (discr K).natAbs/2
 have hdisc:StripGrowth (fun z:ℂ=>(Complex.exp (z*(d:ℂ)))⁻¹):=by
  refine StripGrowth.bounded (Real.exp (4*|d|)) (fun z ha hb ht=>?_)
  rw [<- Complex.exp_neg,norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  apply Real.exp_le_exp.mpr
  exact (neg_le_abs _).trans (by rw [abs_mul];gcongr;exact abs_le.mpr ⟨by linarith,by linarith⟩)
 have hR:StripGrowth (fun z=>(Gammaℝ z)⁻¹):=by
  simpa using qlb 0 (by norm_num)
 have hC:StripGrowth (fun z=>(Gammaℂ z)⁻¹):=by
  simpa only [ofReal_one,Gammaℝ_mul_Gammaℝ_add_one,<- mul_inv] using
   hR.mul (qlb 1 (by norm_num))
 have harch:StripGrowth (fun z=>(vm K z)⁻¹):=by
  simpa only [vm,mul_inv,inv_pow,d] using
   (hdisc.mul (hR.pow (nrRealPlaces K))).mul (hC.pow (nrComplexPlaces K))
 obtain ⟨A,hA,h⟩:=harch
 have hq5:q5 K=fun z=>qbn K z*(v8 K).xi z:=rfl
 rw [hq5]
 refine StripGrowth.mul (f:=qbn K) (g:=(v8 K).xi) ?_ hxi
 refine ⟨A,hA,fun z ha hb ht=>?_⟩
 have h1:1<=‖z‖:=by linarith [abs_im_le_norm z]
 have he:=congrArg norm (qer K z)
 rw [norm_mul] at he
 exact (show ‖qbn K z‖<=‖z‖*‖qbn K z‖ by
  simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (qbn K z))).trans
  (he.le.trans (h z ha hb ht))
lemma qmn (K:Type) [Field K] [NumberField K] {s:ℂ} (ha:-(1/2:ℝ)<=s.re) (hb:s.re<=7/2):‖q5 K s‖<=Real.exp (vf*Module.finrank ℚ K) * (discr K).natAbs*‖s+2‖^(Module.finrank ℚ K+1):=by
 let n:=Module.finrank ℚ K+1
 let F:=fun z:ℂ=>q5 K z/(z+2)^n
 have hn (z:ℂ) (hz:-(1/2:ℝ)<=z.re):1<=‖z+2‖:=by
   have h:=(le_abs_self _).trans (abs_re_le_norm (z+2))
   simp only [add_re,re_ofNat] at h
   linarith
 have hd (z:ℂ) (hz:-(1/2:ℝ)<=z.re):DifferentiableAt ℂ F z:=by
   exact (qba K z).div (by fun_prop) (pow_ne_zero n (norm_ne_zero_iff.mp (by linarith [hn z hz])))
 have hF:DiffContOnCl ℂ F (re ⁻¹' Ioo (-(1/2:ℝ)) (7/2)):=by
   constructor
   . exact fun z hz=>(hd z hz.1.le).differentiableWithinAt
   . rw [closure_preimage_re,closure_Ioo (by norm_num)]
     exact fun z hz=>(hd z hz.1).continuousAt.continuousWithinAt
 obtain ⟨A,hA,hg⟩:=qkk K
 have hbd (z:ℂ) (hz:z.re=-(1/2:ℝ)\/z.re=7/2) :
     ‖F z‖<=Real.exp (vf*Module.finrank ℚ K)*(discr K).natAbs:=by
   have hza:-(1/2:ℝ)<=z.re:=by rcases hz with h|h <;> norm_num [h]
   rw [show ‖F z‖=‖q5 K z‖/‖z+2‖^n by simp [F],div_le_iff₀ (pow_pos (by linarith [hn z hza]) _)]
   exact qmo K hz
 have h:=PhragmenLindelof.vertical_strip hF (C:=Real.exp (vf*Module.finrank ℚ K)*(discr K).natAbs)
   (by
     refine ⟨1/2,by linarith [Real.pi_gt_three],3*A,Asymptotics.IsBigO.of_bound 1 ?_⟩
     rw [eventually_inf_principal,eventually_comap]
     filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht z he hz
     change |z.im|=t at he
     subst t
     have hlow:=hn z hz.1.le
     change ‖q5 K z/(z+2)^n‖<=1*‖Real.exp _‖
     rw [norm_div,norm_pow,Real.norm_of_nonneg (Real.exp_pos _).le,one_mul]
     apply (div_le_self (norm_nonneg _) (one_le_pow₀ hlow)).trans
     apply (hg z hz.1.le hz.2.le ht).trans
     apply Real.exp_le_exp.mpr
     have h':=Real.add_one_le_exp (1/2*|z.im|)
     nlinarith [mul_le_mul_of_nonneg_left h' hA,mul_nonneg hA (abs_nonneg z.im)]
   ) (fun z h=>hbd z (Or.inl h)) (fun z h=>hbd z (Or.inr h)) ha hb
 change ‖q5 K s/(s+2)^n‖<=_ at h
 rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (by linarith [hn s ha]) _)] at h
 exact h
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex Set Metric Filter NumberField
open scoped Topology
variable (K:Type) [Field K] [NumberField K]
def qj4 (t:ℝ):=2*vf*Module.finrank ℚ K +
 Real.log (discr K).natAbs+(Module.finrank ℚ K+1:ℝ)*Real.log (|t|+6)
lemma qli (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ} (hδ:0 < δ) (t:ℝ):∀ w∈ball (2+(t:ℂ)*I) (3/2-δ/2), Real.log ‖q5 K w/q5 K (2+(t:ℂ)*I)‖<=qj4 K t:=by
 let c:ℂ:=2+(t:ℂ)*I
 have hc:c.re=2:=by simp [c]
 have hcim:c.im=t:=by simp [c]
 intro w hw
 have hh:‖w-c‖ < 3/2-δ/2:=by simpa only [c,<- dist_eq_norm] using mem_ball.mp hw
 have hre:=abs_re_le_norm (w-c)
 rw [sub_re,hc] at hre
 have hw1:1/2 < w.re:=by linarith [(abs_le.mp hre).1]
 have hw2:w.re<=7/2:=by linarith [(abs_le.mp hre).2]
 have hwb:=qmn K (s:=w) (by linarith) hw2
 have hwpos:=norm_pos_iff.mpr (qbz K hRH hw1)
 have hcpos:=norm_pos_iff.mpr (qbz K hRH (s:=c) (by rw [hc];norm_num))
 have hn:‖w+2‖<=|t|+6:=by
  have h1:=norm_add_le (w-c) (c+2)
  rw [show w-c+(c+2)=w+2 by ring] at h1
  have h2:=norm_le_abs_re_add_abs_im (c+2)
  simp only [add_re,re_ofNat,hc,add_im,im_ofNat,add_zero,hcim] at h2
  norm_num at h2
  linarith
 have hD:(0:ℝ) < (discr K).natAbs:=by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 have hlog:=Real.log_le_log hwpos (hwb.trans (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity)))
 have ht:0 < |t|+6:=by positivity
 rw [Real.log_mul (mul_pos (Real.exp_pos _) hD).ne' (pow_pos ht _).ne',
  Real.log_mul (Real.exp_pos _).ne' hD.ne',Real.log_exp,Real.log_pow] at hlog
 have hc1:1<=‖c-1‖:=by
  have h:=abs_re_le_norm (c-1)
  norm_num [sub_re,hc] at h
  exact h
 have hcZ:=qgr K (s:=c) (by rw [hc];norm_num)
 have hlow:-(vf*Module.finrank ℚ K)<=Real.log ‖q5 K c‖:=by
  rw [qhw K (by intro he;simp [he] at hc),
   (qd0 K).2 c (by rw [hc];norm_num),norm_mul,
   Real.log_mul (by linarith) (norm_ne_zero_iff.mpr (L0.qfp K (by rw [hc];norm_num)))]
  linarith [(abs_le.mp hcZ).1,Real.log_nonneg hc1]
 change Real.log ‖q5 K w/q5 K c‖<=_
 rw [norm_div,Real.log_div hwpos.ne' hcpos.ne']
 simp only [Nat.cast_add,Nat.cast_one] at hlog
 dsimp [qj4]
 linarith
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex NumberField Metric Set Filter
open scoped Topology
lemma qlh (K:Type) [Field K] [NumberField K] (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ} (hδ:0 < δ) (hδ':δ<=1/4) (s:ℂ) (hl:1/2+δ<=s.re) (hr:s.re<=2):‖logDeriv (q5 K) s‖<=48*qj4 K s.im/δ^2:=by
 let c:ℂ:=2+(s.im:ℂ)*I
 have hc:c.re=2:=by simp [c]
 have ht:c.im=s.im:=by simp [c]
 have hR:0 < 3/2-δ/2:=by linarith
 have hz:dist s c<=(3/2-δ/2)-2*(δ/4):=by
  rw [dist_eq_norm,show s-c=((s.re-2:ℝ):ℂ) by apply Complex.ext <;> simp [hc,ht],norm_real,Real.norm_eq_abs,
   abs_of_nonpos (by linarith)]
  linarith
 have hn (w:ℂ) (hw:w∈ball c (3/2-δ/2)):q5 K w≠0:=by
  apply qbz K hRH
  have hh:=abs_re_le_norm (w-c)
  rw [sub_re,hc,<- dist_eq_norm] at hh
  linarith [mem_ball.mp hw,(abs_le.mp hh).1]
 have hm:=qli K hRH hδ s.im
 have h0:=hm c (mem_ball_self hR)
 change Real.log ‖q5 K c/q5 K c‖<=_ at h0
 rw [div_self (hn c (mem_ball_self hR)),norm_one,Real.log_one] at h0
 apply (qkm (by linarith:0 < δ/4) hR hz (qba K).differentiableOn hn hm).trans
 rw [div_le_div_iff₀ (by positivity) (by positivity)]
 nlinarith [mul_nonneg (mul_nonneg hδ.le (sq_nonneg δ)) h0]
lemma qne (K:Type) [Field K] [NumberField K] (t:ℝ):qj4 K t<=(2*|vf|+12) * (Real.log (discr K).natAbs+Module.finrank ℚ K)*(1+|t|):=by
 have hn:(1:ℝ)<=Module.finrank ℚ K:=by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
 have hD:0<=Real.log (discr K).natAbs:=Real.log_nonneg
   (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
 have hlog:=Real.log_le_sub_one_of_pos (show 0 < |t|+6 by positivity)
 let n:ℝ:=Module.finrank ℚ K
 let D:=Real.log (discr K).natAbs
 change 2*vf*n+D+(n+1)*Real.log (|t|+6)<=(2*|vf|+12)*(D+n)*(1+|t|)
 have hn':1<=n:=hn
 have hD':0<=D:=hD
 calc
   _<=2*|vf| *n+D+(2*n)*(|t|+6):=by
     have hp:0<=Real.log (|t|+6):=Real.log_nonneg (by linarith [abs_nonneg t])
     gcongr <;> first | exact le_abs_self _ | linarith
   _<=(2*|vf|+12)*(D+n)*(1+|t|):=by
     nlinarith only [hD',abs_nonneg vf,mul_nonneg (abs_nonneg vf) hD',
       mul_nonneg hD' (abs_nonneg t),mul_nonneg (by linarith:0<=n) (abs_nonneg t),
       mul_nonneg (mul_nonneg (abs_nonneg vf) (by linarith:0<=D+n)) (abs_nonneg t)]
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex Set MeasureTheory Filter
open scoped Topology
def qab (x:ℝ):ℂ :=
 (Ioc 0 1).indicator (fun t:ℝ=>(1-(t:ℂ))^3/(3*t)) x
lemma qo7 {s:ℂ} (hs:1 < s.re):HasMellin qab s (vp s/(s-1)):=by
 have hm:=hasMellin_cpow_Ioc (-1) (s:=s) (by simp;linarith)
 have h0:=hasMellin_one_Ioc (zero_lt_one.trans hs)
 have h1:=hasMellin_cpow_Ioc 1 (s:=s) (by simp;linarith)
 have h2:=hasMellin_cpow_Ioc 2 (s:=s) (by norm_num;linarith)
 have hA:=hasMellin_const_smul hm.1 (1/3:ℂ)
 have hB:=hasMellin_sub hA.1 h0.1
 have hC:=hasMellin_add hB.1 h1.1
 have hD:=hasMellin_const_smul h2.1 (1/3:ℂ)
 have h:=hasMellin_sub hC.1 hD.1
 rw [hC.2,hB.2,hA.2,hm.2,h0.2,h1.2,hD.2,h2.2] at h
 convert h using 1 <;> first | rfl | skip
 . funext x
   by_cases hx:x∈Ioc (0:ℝ) 1
   . have hx0:(x:ℂ)≠0:=ofReal_ne_zero.mpr hx.1.ne'
     simp [qab,hx,smul_eq_mul,cpow_neg]
     field_simp
     ring
   . simp [qab,hx]
 . have h0':s≠0:=ne_zero_of_re_pos (by linarith)
   have h1':s+1≠0:=ne_zero_of_re_pos (by simp;linarith)
   have h2':s+2≠0:=ne_zero_of_re_pos (by simp;linarith)
   have hm':s-1≠0:=ne_zero_of_re_pos (by simp;linarith)
   simp only [vp,smul_eq_mul,<- sub_eq_add_neg]
   field_simp
   ring
lemma qmt {x:ℝ} (hx:0 < x):mellinInv 2 (fun s=>vp s/(s-1)) x=qab x:=by
 let z (t:ℝ):=(2:ℂ)+(t:ℂ)*I
 have hz (t:ℝ):(z t).re=2:=by simp [z]
 have he (t:ℝ):mellin qab (z t)=vp (z t)/(z t-1) :=
   (qo7 (by rw [hz];norm_num)).2
 have hi:VerticalIntegrable (mellin qab) 2:=by
   apply rieszKernel_integrable.norm.mono'
   . apply AEStronglyMeasurable.congr _ (Filter.Eventually.of_forall fun t=>(he t).symm)
     simp only [div_eq_mul_inv]
     exact rieszKernel_integrable.1.mul (show AEStronglyMeasurable (fun t:ℝ=>(z t-1)⁻¹) from (by dsimp [z];fun_prop:Measurable _).aestronglyMeasurable)
   . filter_upwards with t
     change ‖mellin qab (z t)‖<=‖vp (z t)‖
     rw [he,norm_div]
     apply div_le_self (norm_nonneg _)
     have h:=abs_re_le_norm (z t-1)
     norm_num [hz] at h
     exact h
 have hct:ContinuousAt qab x:=by
   have h:ContinuousAt (fun t:ℝ=>((max (1-t) 0:ℝ):ℂ)^3/(3*t)) x:=by
     apply ContinuousAt.div (by fun_prop) (by fun_prop)
     exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hx.ne')
   apply h.congr_of_eventuallyEq
   filter_upwards [lt_mem_nhds hx] with t ht
   by_cases h:t<=1
   . simp [qab,ht,h]
   . simp [qab,h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
 have hd (t:ℝ):mellin qab ((2:ℂ)+(t:ℂ)*I)=_:=he t
 simpa only [mellinInv,hd,z,ofReal_ofNat] using mellinInv_mellin_eq 2 qab hx
   (qo7 (by norm_num:1 < ((2:ℝ):ℂ).re)).1 hi hct
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex MeasureTheory Set Finset NumberField
open scoped Real
lemma qlv (f:ℕ->ℝ) (hf:LSeriesSummable (fun n=>(f n:ℂ)) 2)
   {N:ℕ} (hN:0 < N) :
   (qah f N:ℂ)=(1/(2*Real.pi):ℝ) • ∫ t:ℝ,
     let s:=(2:ℂ)+(t:ℂ)*I
     LSeries (fun n=>(f n:ℂ)) s*((N:ℂ)^s*vp s):=by
 let z (t:ℝ):=(2:ℂ)+(t:ℂ)*I
 let g (n:ℕ):=(f n:ℂ)
 let K (t:ℝ):=(N:ℂ)^(z t)*vp (z t)
 have hN':(0:ℝ) < N:=by exact_mod_cast hN
 have hre (t:ℝ):(z t).re=2:=by simp [z]
 have hzct:Continuous z:=by dsimp [z];fun_prop
 have hK:Integrable K:=by
   apply (rieszKernel_integrable.norm.const_mul ((N:ℝ)^2)).mono'
   . apply Continuous.aestronglyMeasurable
     dsimp only [K,vp]
     apply Continuous.mul
     . exact hzct.const_cpow (.inl (by exact_mod_cast hN.ne':(N:ℂ)≠0))
     . apply Continuous.div continuous_const (by dsimp [z];fun_prop)
       intro t
       apply mul_ne_zero (mul_ne_zero (ne_zero_of_re_pos (by rw [hre];norm_num)) _) _
       all_goals apply ne_zero_of_re_pos;norm_num [hre]
   . apply Filter.Eventually.of_forall
     intro t
     change ‖(N:ℂ)^(z t)*vp (z t)‖<=(N:ℝ)^2*‖vp (z t)‖
     rw [norm_mul,norm_natCast_cpow_of_pos hN,hre,Real.rpow_two]
 let F (n:ℕ) (t:ℝ):=LSeries.term g (z t) n*K t
 have hnorm (n:ℕ) (t:ℝ):‖F n t‖=‖LSeries.term g 2 n‖*‖K t‖:=by
   simp only [F,norm_mul,LSeries.norm_term_eq,hre,re_ofNat]
 have hi (n:ℕ):Integrable (F n):=by
   apply (hK.norm.const_mul ‖LSeries.term g 2 n‖).mono'
   . apply AEStronglyMeasurable.mul _ hK.1
     by_cases hn:n=0
     . simp [hn];exact aestronglyMeasurable_const
     . apply Continuous.aestronglyMeasurable
       simp only [LSeries.term_of_ne_zero hn]
       apply Continuous.div continuous_const
       . exact hzct.const_cpow (.inl (by exact_mod_cast hn:(n:ℂ)≠0))
       . intro t
         exact cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hn))
   . exact Filter.Eventually.of_forall fun t=>(hnorm n t).le
 have hs:Summable (fun n=>∫ t,‖F n t‖):=by
   simp_rw [hnorm,integral_const_mul]
   exact hf.norm.mul_right _
 let A:=(1/(2*Real.pi):ℝ)
 have e (n:ℕ):A • (∫ t,F n t)=g n*z7 ((n:ℝ)/N):=by
   by_cases hn:n=0
   . subst n;simp [F,z7]
   have hn':(0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn
   rw [<- qoy (div_pos hn' hN'),mellinInv,mul_smul_comm]
   change A • _=A • (g n*_)
   rw [<- integral_const_mul]
   congr 1
   apply integral_congr_ae
   filter_upwards with t
   change LSeries.term g (z t) n*((N:ℂ)^z t*_)=g n*(((((n:ℝ)/N:ℝ):ℂ)^(-z t))*_)
   rw [LSeries.term_of_ne_zero hn,ofReal_div,div_cpow_ofReal_nonneg hn'.le hN'.le]
   simp only [ofReal_natCast,cpow_neg,div_eq_mul_inv,inv_inv,z,ofReal_ofNat]
   ring
 have hswap:=integral_tsum_of_summable_integral_norm hi hs
 have ht (t:ℝ):∑' n,F n t=LSeries g (z t)*K t:=tsum_mul_right
 simp_rw [ht] at hswap
 change _=A • ∫ t,LSeries g (z t)*K t
 simp only [Complex.real_smul] at e ⊢
 rw [<- hswap,<- tsum_mul_left,show (fun n=>(A:ℂ)*∫ t,F n t) =
   (fun n=>g n*z7 ((n:ℝ)/N)) from funext e]
 rw [tsum_eq_sum (s:=Finset.Icc 1 N)]
 . simp only [qah,ofReal_sum,ofReal_mul,ofReal_pow,ofReal_sub,
     ofReal_one,ofReal_div,ofReal_natCast]
   apply Finset.sum_congr rfl
   intro n hn
   have hn':=Finset.mem_Icc.mp hn
   have hpos:(0:ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
   have hle:(n:ℝ)<=N:=by exact_mod_cast hn'.2
   simp [g,z7,div_pos hpos hN',(div_le_one hN').mpr hle]
 . intro n hn
   have hmem:(n:ℝ)/N ∉ Set.Ioc 0 1:=by
     intro h
     exact hn (Finset.mem_Icc.mpr ⟨by
       have:(0:ℝ)<n:=(div_pos_iff_of_pos_right hN').mp h.1
       exact_mod_cast this,by exact_mod_cast (div_le_one hN').mp h.2⟩)
   simp [z7,hmem]
end OMA.H0
end
