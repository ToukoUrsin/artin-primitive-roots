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

Part used: namespace `OMA.H0`, third part (the uniform Chebyshev-type bound `qkg`).
Changes, made on 29 and 30 November 2026: ported to Lean 4.36.0 and Mathlib fc4f59e5, and split into
the files of this directory; proofs were repaired where the port required it.
Changes Copyright 2026 Touko Ursin. This file is released under the Apache
License, Version 2.0; see the LICENSE and NOTICE files.
-/
import ArtinPrimitiveRoots.Port.H0b

-- the ported proofs were written for a larger default budget
set_option maxHeartbeats 1600000

noncomputable section
namespace OMA.H0
open Complex MeasureTheory Set Filter
open scoped Topology
lemma qmq {f:ℂ->ℂ} {a b C:ℝ} (hab:a<=b) (hd:∀ z:ℂ,a<=z.re->z.re<=b->DifferentiableAt ℂ f z) (hbound:∀ z:ℂ,a<=z.re->z.re<=b->‖f z‖<=C*(1+z.im^2)⁻¹):(∫ t:ℝ,f ((b:ℂ)+(t:ℂ)*I))=∫ t:ℝ,f ((a:ℂ)+(t:ℂ)*I):=by
 let H (t:ℝ):=∫ u in a..b,f ((u:ℂ)+(t:ℂ)*I)
 let V (u T:ℝ):=∫ t in -T..T,f ((u:ℂ)+(t:ℂ)*I)
 have hrect (T:ℝ):H (-T)-H T+I*V b T-I*V a T=0:=by
   let z:ℂ:=(a:ℂ)+((-T:ℝ):ℂ)*I
   let w:ℂ:=(b:ℂ)+(T:ℂ)*I
   have he:=integral_boundary_rect_eq_zero_of_differentiableOn f z w (fun v hv =>
     (hd v (by simpa [z,w,inf_eq_left.mpr hab,sup_eq_right.mpr hab] using hv.1.1)
       (by simpa [z,w,inf_eq_left.mpr hab,sup_eq_right.mpr hab] using hv.1.2)).differentiableWithinAt)
   simpa [z,w,H,V,smul_eq_mul] using he
 have hi (u:ℝ) (hu:u∈Icc a b):Integrable (fun t:ℝ=>f ((u:ℂ)+(t:ℂ)*I)):=by
   apply (integrable_inv_one_add_sq.const_mul C).mono'
   . apply Continuous.aestronglyMeasurable
     apply continuous_iff_continuousAt.mpr
     intro t
     exact (hd _ (by simpa using hu.1) (by simpa using hu.2)).continuousAt.comp (by fun_prop)
   . exact Eventually.of_forall fun t=>by simpa using hbound ((u:ℂ)+(t:ℂ)*I) (by simpa using hu.1) (by simpa using hu.2)
 have hH (T:ℝ):‖H T‖<=C*(1+T^2)⁻¹*|b-a|:=by
   apply intervalIntegral.norm_integral_le_of_norm_le_const
   intro u hu
   rw [uIoc_of_le hab] at hu
   simpa using hbound ((u:ℂ)+(T:ℂ)*I) (by simpa using hu.1.le) (by simpa using hu.2)
 have ht:Tendsto (fun T:ℝ=>C*(1+T^2)⁻¹*|b-a|) atTop (𝓝 0):=by
   have he:Tendsto (fun T:ℝ=>(1+T^2)⁻¹) atTop (𝓝 0) :=
     tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun T:ℝ=>by linarith:∀ T:ℝ,T^2<=1+T^2) (tendsto_pow_atTop (by decide:2≠0)))
   simpa using (he.const_mul C).mul_const |b-a|
 have hp:Tendsto H atTop (𝓝 0):=squeeze_zero_norm hH ht
 have hm:Tendsto (fun T:ℝ=>H (-T)) atTop (𝓝 0) :=
   squeeze_zero_norm (fun T=>by simpa using hH (-T)) ht
 have hv (u:ℝ) (hu:u∈Icc a b):Tendsto (V u) atTop (𝓝 (∫ t:ℝ,f ((u:ℂ)+(t:ℂ)*I))) :=
   intervalIntegral_tendsto_integral (hi u hu) tendsto_neg_atTop_atBot tendsto_id
 have he:=(((hm.sub hp).add ((hv b ⟨hab,le_rfl⟩).const_mul I)).sub ((hv a ⟨le_rfl,hab⟩).const_mul I))
 have hz:=tendsto_nhds_unique (he.congr hrect) tendsto_const_nhds
 simpa [sub_eq_zero,I_ne_zero] using hz
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex NumberField Set Filter MeasureTheory
open scoped Topology
lemma qn8 (s:ℂ) (hs:1/2<=s.re):‖vp s‖<=54/(1+|s.im|)^3:=by
 have hb (k:ℕ):1+|s.im|<=3*‖s+k‖:=by
  have hr:=(le_abs_self _).trans (abs_re_le_norm (s+k))
  have hi:=abs_im_le_norm (s+k)
  simp only [add_re,natCast_re,add_im,natCast_im,add_zero] at *
  linarith [Nat.cast_nonneg (α:=ℝ) k]
 have h0:=hb 0
 have h1:=hb 1
 have h2:=hb 2
 norm_num at h0 h1 h2
 rw [vp,norm_div,norm_ofNat,norm_mul,norm_mul,
  div_le_div_iff₀ (by
   have h:=abs_nonneg s.im
   exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)]
 have he:=mul_le_mul (mul_le_mul h0 h1 (by positivity) (by positivity)) h2 (by positivity) (by positivity)
 nlinarith only [he]
def v4 (K:Type) [Field K] [NumberField K] (δ:ℝ) :=
 2592*(2*|vf|+12)*(Real.log (discr K).natAbs+Module.finrank ℚ K)/δ^2
def qb7 (K:Type) [Field K] [NumberField K] (y:ℝ) (s:ℂ) :=
 -logDeriv (q5 K) s*((y:ℂ)^s*vp s)
lemma qhe (K:Type) [Field K] [NumberField K] (hRH:ERH.ExtendedRiemannHypothesis K) {δ y:ℝ} (hδ:0 < δ) (hδ':δ<=1/4) (hy:0 < y) (s:ℂ) (hl:1/2+δ<=s.re) (hr:s.re<=2):‖qb7 K y s‖<=(y^s.re*v4 K δ)*(1+s.im^2)⁻¹:=by
 let B:=(2*|vf|+12)*(Real.log (discr K).natAbs+Module.finrank ℚ K)
 have hD:0<=Real.log (discr K).natAbs:=Real.log_nonneg (by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
 have hB:0<=B:=by dsimp [B];positivity
 have hlb:=(qlh K hRH hδ hδ' s hl hr).trans
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (qne K s.im) (by norm_num:(0:ℝ)<=48)) (sq_nonneg δ))
 have ht:=qn8 s (by linarith)
 have hpos:0 < 1+|s.im|:=by positivity
 rw [qb7,norm_mul,norm_neg,norm_mul,norm_cpow_eq_rpow_re_of_pos hy]
 calc
   _<=(48*(B*(1+|s.im|))/δ^2)*(y^s.re*(54/(1+|s.im|)^3)):=by
     exact mul_le_mul hlb (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hy.le _)) (by positivity) (by positivity)
   _=y^s.re*v4 K δ/(1+|s.im|)^2:=by
     dsimp [B,v4];field_simp;ring
   _<=_:=by
     rw [<- div_eq_mul_inv]
     apply div_le_div_of_nonneg_left (by dsimp [v4];positivity) (by positivity)
     nlinarith [sq_abs s.im,abs_nonneg s.im]
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex Set Filter MeasureTheory NumberField
open scoped Real Topology
lemma ql3 (K:Type) [Field K] [NumberField K]:LSeriesSummable (fun n=>(L0.qh K n:ℂ)) 2:=by
 let d:ℝ:=Module.finrank ℚ K
 have h:=(ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(2:ℂ)) (by norm_num)).norm.mul_left d
 apply h.of_norm_bounded
 intro n
 rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
 split_ifs
 . simp
 . simp only [Complex.norm_of_nonneg (L0.v5 K n),
     Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
   rw [<- mul_div_assoc]
   exact div_le_div_of_nonneg_right (L0.qdl K n) (by positivity)
lemma qpo (K:Type) [Field K] [NumberField K] (hRH:ERH.ExtendedRiemannHypothesis K) {y:ℝ} (hy:0 < y) {s:ℂ} (hs:1/2 < s.re):DifferentiableAt ℂ (qb7 K y) s:=by
 have hd:=qba K
 have hl:=(hd.deriv s).div (hd s) (qbz K hRH hs)
 unfold qb7 vp logDeriv
 apply hl.neg.mul
 apply DifferentiableAt.mul
 . apply DifferentiableAt.const_cpow differentiableAt_id
   exact Or.inl (ofReal_ne_zero.mpr hy.ne')
 . apply DifferentiableAt.div (by fun_prop) (by fun_prop)
   apply mul_ne_zero (mul_ne_zero _ _) _
   all_goals apply ne_zero_of_re_pos
   . linarith
   . simp only [add_re,one_re];linarith
   . simp only [add_re,re_ofNat];linarith
lemma qhf (K:Type) [Field K] [NumberField K]
   (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ} (hδ:0 < δ) (hδ':δ<=1/4)
   {N:ℕ} (hN:1<=N) :
   (N:ℝ)/3-1-(N:ℝ)^(1/2+δ)*v4 K δ<=qah (L0.qh K) N /\
   qah (L0.qh K) N<=(N:ℝ)/3 +
     (N:ℝ)^(1/2+δ)*v4 K δ:=by
 let y:ℝ:=N
 have hy:1<=y:=by dsimp [y];exact_mod_cast hN
 have hy':0 < y:=by linarith
 let σ:=1/2+δ
 let z (u t:ℝ):ℂ:=(u:ℂ)+(t:ℂ)*I
 have hre (u t:ℝ):(z u t).re=u:=by simp [z]
 have him (u t:ℝ):(z u t).im=t:=by simp [z]
 let F:=qb7 K y
 have hert:0<=v4 K δ:=by
   have hd:0<=Real.log (discr K).natAbs:=Real.log_nonneg (by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
   dsimp [v4];positivity
 have hdiff (s:ℂ) (h:σ<=s.re):DifferentiableAt ℂ F s :=
   qpo K hRH hy' (by dsimp [σ] at h;linarith)
 have hbd (u t:ℝ) (hu:u∈Icc σ 2) :
     ‖F (z u t)‖<=y^u*v4 K δ*(1+t^2)⁻¹:=by
   simpa only [hre,him] using qhe K hRH hδ hδ' hy' (z u t)
     (by rw [hre];exact hu.1) (by rw [hre];exact hu.2)
 have hσ:σ<=2:=by dsimp [σ];linarith
 have hint (u:ℝ) (hu:u∈Icc σ 2):Integrable (fun t=>F (z u t)):=by
   apply (integrable_inv_one_add_sq.const_mul (y^u*v4 K δ)).mono' _ (.of_forall fun t=>hbd u t hu)
   apply Continuous.aestronglyMeasurable
   apply continuous_iff_continuousAt.mpr
   intro t
   exact (hdiff _ (by rw [hre];exact hu.1)).continuousAt.comp (by dsimp [z];fun_prop)
 have hshift:(∫ t,F (z 2 t))=∫ t,F (z σ t):=by
   apply qmq (C:=y^(2:ℝ)*v4 K δ) hσ (fun s hl _=>hdiff s hl)
   intro s hl hr
   apply (qhe K hRH hδ hδ' hy' s hl hr).trans
   gcongr
 let P (t:ℝ):=(y:ℂ)^(z 2 t)*(vp (z 2 t)/(z 2 t-1))
 have hP:Integrable P:=by
   apply (rieszKernel_integrable.norm.const_mul (y^2)).mono'
   . apply AEStronglyMeasurable.mul
     . apply Continuous.aestronglyMeasurable
       exact (show Continuous (z 2) by dsimp [z];fun_prop).const_cpow (.inl (ofReal_ne_zero.mpr hy'.ne'))
     . simp only [div_eq_mul_inv]
       exact rieszKernel_integrable.1.mul (show Measurable (fun t=>(z 2 t-1)⁻¹) by dsimp [z];fun_prop).aestronglyMeasurable
   . filter_upwards with t
     have hn:=abs_re_le_norm (z 2 t-1)
     norm_num [hre] at hn
     change ‖(y:ℂ)^z 2 t*(vp (z 2 t)/(z 2 t-1))‖<=y^2*‖vp (z 2 t)‖
     rw [norm_mul,norm_div,norm_cpow_eq_rpow_re_of_pos hy',hre,Real.rpow_two]
     exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) hn) (sq_nonneg _)
 let A:=(1/(2*Real.pi):ℝ)
 have hPval:A • (∫ t,P t)=qab y⁻¹:=by
   have h:=qmt (inv_pos.mpr hy')
   simpa only [mellinInv,ofReal_inv,inv_cpow_ofReal_nonneg hy'.le,cpow_neg,inv_inv,ofReal_ofNat,smul_eq_mul,P,z,A] using h
 have hid (t:ℝ):LSeries (fun n=>(L0.qh K n:ℂ)) (z 2 t) *
     ((y:ℂ)^z 2 t*vp (z 2 t))=P t+F (z 2 t):=by
   let s:=z 2 t
   have hs:1 < s.re:=by change 1 < (z 2 t).re;rw [hre];norm_num
   have he:qes K =ᶠ[𝓝 s] dedekindZeta K :=
     Filter.mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds (show s ∈ {w:ℂ | (1:ℝ) < w.re} by change (1:ℝ) < s.re; exact hs)) (fun w hw=>(qd0 K).2 w (by change (1:ℝ) < w.re at hw; exact hw))
   rw [L0.qmv K hs,<- (logDeriv_congr_nhds he).eq_of_nhds,
     ql0 K (by intro h;change s=1 at h;simp [h] at hs)
       (qbz K hRH (by linarith))]
   dsimp [P,F,qb7];ring
 have he:=qlv (L0.qh K) (ql3 K) hN
 change _=A • ∫ t,LSeries _ (z 2 t)*((y:ℂ)^z 2 t*vp (z 2 t)) at he
 simp_rw [hid] at he
 rw [integral_add hP (hint 2 ⟨hσ,le_rfl⟩),smul_add,hPval,hshift] at he
 have hm:=congrArg Complex.re he
 rw [add_re,ofReal_re] at hm
 have hv:0 < y⁻¹:=inv_pos.mpr hy'
 have hv':y⁻¹<=1:=inv_le_one_of_one_le₀ hy
 have hi:y⁻¹∈Ioc 0 1:=⟨hv,hv'⟩
 have heq:qab y⁻¹=((((1-y⁻¹)^3*y/3:ℝ)):ℂ):=by
   simp [qab,hi,div_eq_mul_inv,inv_inv];ring
 have hp:(qab y⁻¹).re<=y/3:=by
   rw [heq,ofReal_re]
   have hpow:(1-y⁻¹)^3<=1:=pow_le_one₀ (by linarith) (by linarith)
   linarith [mul_le_mul_of_nonneg_right hpow hy'.le]
 have hp_lo:y/3-1<=(qab y⁻¹).re:=by
   rw [heq,ofReal_re]
   have h1:(1-y⁻¹)^3*y/3-(y/3-1)=y⁻¹*(1-y⁻¹/3):=by
     field_simp [hy'.ne'];ring
   have h2:0<=y⁻¹*(1-y⁻¹/3):=mul_nonneg hv.le (by linarith)
   linarith
 have hb:‖∫ t,F (z σ t)‖<=y^σ*v4 K δ*Real.pi:=by
   apply (norm_integral_le_integral_norm _).trans
   rw [<- integral_univ_inv_one_add_sq,<- integral_const_mul]
   exact integral_mono (hint σ ⟨le_rfl,hσ⟩).norm (integrable_inv_one_add_sq.const_mul _)
     (fun t=>hbd σ t ⟨le_rfl,hσ⟩)
 have hh:=abs_re_le_norm (A • (∫ t,F (z σ t)))
 rw [norm_smul,Real.norm_of_nonneg (by dsimp [A];positivity)] at hh
 have hA:0<=A:=by dsimp [A];positivity
 have hh':=hh.trans (mul_le_mul_of_nonneg_left hb hA)
 have e:A*(y^σ*v4 K δ*Real.pi)=y^σ*v4 K δ/2:=by
   dsimp [A];field_simp
 have habs:|(A • ∫ t,F (z σ t)).re|<=y^σ*v4 K δ:=by
   have hnn:0<=y^σ*v4 K δ:=by positivity
   linarith
 rw [abs_le] at habs
 change y/3-1-y^σ*v4 K δ<=_/\_<=y/3+y^σ*v4 K δ
 constructor <;> linarith
lemma qlu (K:Type) [Field K] [NumberField K]
   (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ} (hδ:0 < δ) (hδ':δ<=1/4)
   {N:ℕ} (hN:1<=N) :
   qah (L0.qh K) N<=(N:ℝ)/3 +
     (N:ℝ)^(1/2+δ)*v4 K δ :=
 (qhf K hRH hδ hδ' hN).2
end OMA.H0
end
noncomputable section
namespace OMA.H0
open NumberField Finset
lemma qkg:∃ C:ℝ,0 < C /\ ∀ (K:Type) [Field K] [NumberField K],ERH.ExtendedRiemannHypothesis K → ∀ x:ℕ,4<=Real.log x → ∑ n∈Icc 1 x,L0.qh K n<=(8/3:ℝ)*x + C*Real.sqrt x*(Real.log x)^2 * (Real.log (discr K).natAbs+Module.finrank ℚ K):=by
 let B:=2592*(2*|vf|+12)
 refine ⟨32*Real.exp 1*B,by dsimp [B];positivity,?_⟩
 intro K _ _ hRH x hx
 have hx0:0 < x:=by
  by_contra! h
  have he:x=0:=by omega
  norm_num [he] at hx
 have hx':(0:ℝ)<x:=by exact_mod_cast hx0
 let y:ℝ:=2*x
 have hy:0 < y:=by dsimp [y];positivity
 have hylog:Real.log y=Real.log 2+Real.log x:=Real.log_mul (by norm_num) hx'.ne'
 have hlog:4<=Real.log y:=by linarith [Real.log_nonneg (by norm_num:(1:ℝ)<=2)]
 have hlog':0 < Real.log y:=by linarith
 let δ:=1/Real.log y
 have hδ:0 < δ:=by dsimp [δ];positivity
 have hδ':δ<=1/4:=by dsimp [δ];rw [div_le_div_iff₀ hlog' (by norm_num)];linarith
 have ha:=qlu K hRH hδ hδ' (N:=2*x) (by omega)
 have hb:=qn6 _ (L0.v5 K) hx0
 push_cast at ha
 change _<=y/3+y^(1/2+δ)*v4 K δ at ha
 have hpow:y^(1/2+δ)=Real.sqrt y*Real.exp 1:=by
  rw [Real.rpow_add hy,<- Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy]
  dsimp [δ];rw [mul_one_div_cancel hlog'.ne']
 have hd:0<=Real.log (discr K).natAbs+Module.finrank ℚ K:=by
  have:=Real.log_nonneg (show 1<=((discr K).natAbs:ℝ) by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
  positivity
 have hE:v4 K δ=B*(Real.log (discr K).natAbs+Module.finrank ℚ K)*(Real.log y)^2:=by
  dsimp [v4,B,δ];simp only [div_eq_mul_inv,one_mul,<- inv_pow,inv_inv]
 have hyroot:Real.sqrt y<=2*Real.sqrt x:=by
  rw [show y=2*(x:ℝ) from rfl,Real.sqrt_mul (by norm_num:0<=(2:ℝ))]
  gcongr;exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
 have hlogsq:(Real.log y)^2<=(2*Real.log x)^2:=by
  gcongr
  linarith [Real.log_le_sub_one_of_pos (by norm_num:0 < (2:ℝ))]
 rw [hpow,hE] at ha
 have hB:0<=B:=by dsimp [B];positivity
 have hprod:=mul_le_mul (mul_le_mul_of_nonneg_right hyroot (Real.exp_pos 1).le)
  (mul_le_mul_of_nonneg_left hlogsq (mul_nonneg hB hd))
  (by positivity) (by positivity)
 dsimp [y] at ha hprod
 linarith only [hb,ha,hprod]
end OMA.H0
