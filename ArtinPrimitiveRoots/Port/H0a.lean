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

Part used: namespace `OMA.H0`, first part.
Changes, made on 29 and 30 November 2026: ported to Lean 4.36.0 and Mathlib fc4f59e5, and split into
the files of this directory; proofs were repaired where the port required it.
Changes Copyright 2026 Touko Ursin. This file is released under the Apache
License, Version 2.0; see the LICENSE and NOTICE files.
-/
import ArtinPrimitiveRoots.Port.R0
import ArtinPrimitiveRoots.Port.L0

-- the ported proofs were written for a larger default budget
set_option maxHeartbeats 1600000

noncomputable section
namespace OMA.H0
open Complex NumberField NumberField.InfinitePlace Set Filter Asymptotics
open OMA.R0
open Z0.AbelianQuotient.T0
open scoped Topology NumberField
variable (K:Type) [Field K] [NumberField K]
lemma qpr:vm K 0=0:=by
 have h:=Fintype.card_pos (α:=InfinitePlace K)
 rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at h
 have hr:Gammaℝ 0=0:=by simp [Gammaℝ_def]
 have hc:Gammaℂ 0=0:=by simp [Gammaℂ_def]
 by_cases he:nrRealPlaces K=0
 . have hn:nrComplexPlaces K≠0:=by omega
   simp [vm,hr,hc,he,hn]
 . simp [vm,hr,he]
def qbn:ℂ->ℂ:=dslope (fun s=>(vm K s)⁻¹) 0
lemma qms:Differentiable ℂ (qbn K):=by
 apply differentiableOn_univ.mp
 exact (Complex.differentiableOn_dslope univ_mem).mpr (qdj K).differentiableOn
lemma qer (s:ℂ):s*qbn K s=(vm K s)⁻¹:=by
 simpa [qbn,qpr,smul_eq_mul] using
  sub_smul_dslope (fun z=>(vm K z)⁻¹) 0 s
def q5 (s:ℂ):=qbn K s*(v8 K).xi s
lemma qba:Differentiable ℂ (q5 K) :=
 (qms K).mul (v8 K).entire
def qes (s:ℂ):=q5 K s/(s-1)
lemma qhw {s:ℂ} (hs:s≠1):q5 K s=(s-1)*qes K s:=by
 unfold qes
 field_simp [sub_ne_zero.mpr hs]
lemma qd0:ERH.IsDedekindZeta K (qes K):=by
 constructor
 . exact (qba K).differentiableOn.div
     (differentiable_id.sub_const _).differentiableOn (fun s hs=>sub_ne_zero.mpr hs)
 . intro s hs
   have hs':s≠1:=fun e=>by simp [e] at hs
   rw [qes,q5,(v8 K).series s hs,
     div_eq_iff (sub_ne_zero.mpr hs')]
   calc
     _=(s*qbn K s)*vm K s*((s-1)*dedekindZeta K s):=by ring
     _=_:=by rw [qer,inv_mul_cancel₀ (qce K (by linarith))];ring
lemma qnm:q5 K 1≠0:=by
 have h:=qer K 1
 rw [one_mul] at h
 rw [q5,h]
 apply mul_ne_zero (inv_ne_zero (qce K (by norm_num)))
 change (1:ℂ)*(1-1)*(ve K).Λ₀ 1 +
  (qkt K:ℂ)*(Fintype.card (ClassGroup (𝓞 K)):ℂ)≠0
 have hr:=Units.regulator_pos K
 have ht:=Units.torsionOrder_pos K
 have ha:0 < qkt K:=by unfold qkt;positivity
 simpa only [sub_self,mul_zero,zero_mul,zero_add] using
  mul_ne_zero (ofReal_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
lemma qbz (hRH:ERH.ExtendedRiemannHypothesis K) {s:ℂ} (hs:1/2 < s.re):q5 K s≠0:=by
 by_cases he:s=1
 . exact he ▸ qnm K
 rw [qhw K he]
 apply mul_ne_zero (sub_ne_zero.mpr he)
 have spec:=qd0 K
 rcases lt_trichotomy s.re 1 with h | h | h
 . intro hz
   exact hs.ne' (hRH _ spec s (by linarith) h hz)
 . have es:s=1+I*s.im:=by
     conv_lhs=>rw [<- re_add_im s,h,ofReal_one,mul_comm]
   have ht:s.im≠0:=fun hz=>he (by simpa [hz] using es)
   rw [es]
   apply L0.qmc
   . have hv:Tendsto (fun x:ℝ=>q5 K (1+x)) (𝓝[>] 0) (𝓝 (q5 K 1)):=by
       apply ((qba K 1).continuousAt.tendsto).comp
       exact (by simpa [Pi.add_def] using ((continuous_const.add Complex.continuous_ofReal).tendsto (0:ℝ)) :
         Tendsto (fun x:ℝ=>(1:ℂ)+x) (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds
     have hxne:∀ᶠ x:ℝ in 𝓝[>] 0,(x:ℂ)≠0 :=
       eventually_nhdsWithin_of_forall fun x hx=>ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
     apply (isBigO_mul_iff_isBigO_div hxne).mp
     apply (hv.isBigO_one ℂ).congr' _ EventuallyEq.rfl
     filter_upwards [hxne] with x hx
     rw [qhw K (by simpa using hx:(1:ℂ)+x≠1)]
     simp
   . exact spec.1.differentiableAt (isOpen_compl_singleton.mem_nhds (by simp [ht]))
   . exact (spec.1.differentiableAt (isOpen_compl_singleton.mem_nhds (by simp [ht]))).continuousAt
   . intro x hx
     have hh:=L0.qlq K (1+x) s.im (by linarith)
     push_cast at hh
     simpa only [spec.2 _ (by simp [hx]:1 < (1+(x:ℂ)).re),
       spec.2 _ (by simpa using hx:1 < (1+(x:ℂ)+I*s.im).re),
       spec.2 _ (by simpa [mul_re] using hx:1 < (1+(x:ℂ)+2*I*s.im).re)] using hh
 . rw [spec.2 s h]
   exact L0.qfp K h
end OMA.H0
end
namespace OMA.H0
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology
lemma qkz (P:WeakFEPair ℂ) (a b:ℝ):∃ C:ℝ,∀ s:ℂ,a<=s.re->s.re<=b->‖P.Λ₀ s‖<=C:=by
 let k (s:ℂ) (t:ℝ):=(t:ℂ)^(s-1) • P.f_modif t
 have hi (s:ℂ):IntegrableOn (k s) (Ioi 0) :=
   (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
 refine ⟨∫ t in Ioi (0:ℝ),‖k a t‖+‖k b t‖,?_⟩
 intro s ha hb
 apply (norm_integral_le_integral_norm (k s)).trans
 apply integral_mono_ae (hi s).norm ((hi a).norm.add (hi b).norm)
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 have ht':0 < t:=ht
 change ‖k s t‖<=‖k a t‖+‖k b t‖
 simp only [k,norm_smul,norm_cpow_eq_rpow_re_of_pos ht',sub_re,one_re,ofReal_re]
 rcases le_total t 1 with h | h
 . exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht' h (sub_le_sub_right ha 1))
     (norm_nonneg (P.f_modif t))).trans (le_add_of_nonneg_right (by positivity))
 . exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h (sub_le_sub_right hb 1))
     (norm_nonneg (P.f_modif t))).trans (le_add_of_nonneg_left (by positivity))
lemma qjj (s:ℂ):‖Gammaℝ (conj s)‖=‖Gammaℝ s‖:=by
 simp only [Gammaℝ_def,norm_mul,norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
 rw [show conj s/2=conj (s/2) by rw [map_div₀,map_ofNat],Gamma_conj,norm_conj]
 simp
lemma qln (s:ℂ):‖Gammaℂ (conj s)‖=‖Gammaℂ s‖:=by
 rw [<- Gammaℝ_mul_Gammaℝ_add_one,<- Gammaℝ_mul_Gammaℝ_add_one]
 rw [show conj s+1=conj (s+1) by simp]
 simp only [norm_mul,qjj]
lemma ql5 {s:ℂ} (hs:s.re=-(1/2:ℝ)):‖Gammaℝ (1-s)‖=‖Gammaℝ s‖*(‖s‖/(2*Real.pi)) /\ ‖Gammaℂ (1-s)‖=‖Gammaℂ s‖*(‖s‖/(2*Real.pi)) * (‖s+1‖/(2*Real.pi)):=by
 have he:1-s=conj (s+2):=by apply Complex.ext <;> simp [hs];ring
 have h0:s≠0:=by intro h;simp [h] at hs
 have h1:s+1≠0:=by
  intro h
  have:=congrArg re h
  norm_num [hs] at this
 rw [he,qjj,qln,Gammaℝ_add_two h0,
  show s+2=s+1+1 by ring,Gammaℂ_add_one h1,Gammaℂ_add_one h0]
 simp only [norm_mul,norm_div,norm_ofNat,Complex.norm_of_nonneg Real.pi_pos.le]
 constructor <;> ring
end OMA.H0
noncomputable section
namespace OMA.H0
open Complex NumberField L0
open scoped Topology
private def σ₀:ℝ:=3/2
lemma qpy:1 < σ₀:=by norm_num [σ₀]
def qic (n:ℕ):=(n:ℝ)^(-σ₀)
private lemma basic_sum:Summable (fun n:ℕ=>ArithmeticFunction.vonMangoldt n*qic n):=by
 have h:=(ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(σ₀:ℂ)) qpy).norm
 apply h.congr
 intro n
 by_cases hn:n=0
 . simp [hn,LSeries.term]
 . rw [LSeries.term,if_neg hn,norm_div]
   change ‖((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)‖/_=_
   rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
     norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),ofReal_re,qic,
     Real.rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]
def qhv (K:Type) [Field K] [NumberField K] (u:q8 K × ℕ) :=
 Real.log (Ideal.absNorm u.1.1)*qic (vd K u)
lemma qmf (K:Type) [Field K] [NumberField K]:Summable (qhv K):=by
 apply (D0.qcl K qpy).congr
 intro u
 simp only [qhv,qic,vd,Nat.cast_pow,<- Real.rpow_natCast_mul (Nat.cast_nonneg _)]
 congr 2
 ring
lemma qo9 (K:Type) [Field K] [NumberField K]:(∑' u,qhv K u)<=(Module.finrank ℚ K:ℝ)*∑' n,ArithmeticFunction.vonMangoldt n*qic n:=by
 have h:=(qmf K).hasSum.tsum_fiberwise (vd K)
 rw [<- h.tsum_eq,<- tsum_mul_left]
 apply h.summable.tsum_le_tsum _ (basic_sum.mul_left _)
 intro n
 change (∑' u:{v:q8 K × ℕ // vd K v=n},
   Real.log (Ideal.absNorm u.1.1.1)*qic (vd K u.1))<=_
 let T:={v:q8 K × ℕ // vd K v=n}
 have eqn (u:T):vd K u.1=n:=u.2
 simp_rw [eqn,tsum_mul_right]
 rw [<- mul_assoc]
 exact mul_le_mul_of_nonneg_right (qdl K n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
def vf:ℝ :=
 (2/Real.log 2)*∑' n,ArithmeticFunction.vonMangoldt n*qic n
lemma qpf (K:Type) [Field K] [NumberField K] {s:ℂ} (hs:3/2<=s.re):‖∑' P:q8 K,-log (1-(Ideal.absNorm P.1:ℂ)^(-s))‖ <= vf*Module.finrank ℚ K:=by
 let f (P:q8 K):=-log (1-(Ideal.absNorm P.1:ℂ)^(-s))
 let g (u:q8 K × ℕ):=(2/Real.log 2)*qhv K u
 let inc (P:q8 K):q8 K × ℕ:=(P,0)
 have hg:Summable g:=(qmf K).mul_left _
 have pos2:0 < Real.log 2:=Real.log_pos (by norm_num)
 have hnon (u:q8 K × ℕ):0<=g u:=by
   have hN:=D0.zl K (p_:=u.1)
   have hl:0<=Real.log (Ideal.absNorm u.1.1):=Real.log_nonneg (by linarith)
   dsimp [g,qhv,qic]
   positivity
 have hinj:Function.Injective inc:=fun _ _ h=>congrArg Prod.fst h
 have hle (P:q8 K):‖f P‖<=g (inc P):=by
   let N:=Ideal.absNorm P.val
   have hN:(2:ℝ)<=N:=D0.zl K
   have hN':0 < (N:ℝ):=by linarith
   have hz:‖(N:ℂ)^(-s)‖<=qic N:=by
     rw [norm_natCast_cpow_of_pos (by exact_mod_cast hN'),neg_re]
     exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
   have hsmall:qic N<=1/2:=by
     calc
       _<=(N:ℝ)^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [σ₀])
       _<=_:=by rw [Real.rpow_neg_one,one_div];exact (inv_le_inv₀ hN' (by norm_num)).mpr hN
   have hh:=norm_log_one_add_half_le_self (z:=-((N:ℂ)^(-s))) (by simpa using hz.trans hsmall)
   have hlog:=Real.log_le_log (by norm_num:0 < (2:ℝ)) hN
   have hfac:(3/2:ℝ)<=2/Real.log 2*Real.log N:=by
     rw [div_mul_eq_mul_div,le_div_iff₀ pos2]
     linarith
   change ‖-log (1-(N:ℂ)^(-s))‖<=2/Real.log 2*(Real.log N*qic (N^(0+1)))
   rw [norm_neg,pow_one,<- mul_assoc]
   apply le_trans _ (mul_le_mul hfac hz (norm_nonneg _) (by linarith))
   simpa [sub_eq_add_neg] using hh
 have hf:=(hg.comp_injective hinj).of_nonneg_of_le (fun P=>norm_nonneg (f P)) hle
 apply (norm_tsum_le_tsum_norm hf).trans
 apply (hf.tsum_le_tsum_of_inj inc hinj (fun u _=>hnon u) hle hg).trans
 rw [show (∑' u,g u)=(2/Real.log 2)*∑' u,qhv K u by exact tsum_mul_left]
 unfold vf
 calc
   _<=_:=mul_le_mul_of_nonneg_left (qo9 K) (by positivity)
   _=_:=by ring
lemma qgr (K:Type) [Field K] [NumberField K] {s:ℂ} (hs:3/2<=s.re) :
  |Real.log ‖dedekindZeta K s‖|<=vf*Module.finrank ℚ K:=by
 rw [zb K (by linarith),norm_exp,Real.log_exp]
 exact (Complex.abs_re_le_norm _).trans (qpf K hs)
end OMA.H0
end
namespace OMA.H0
open Finset
lemma ql1 (a:ℤ) (ha:1 < a.natAbs) (M:ℕ) (S:Finset ℕ) (hS:∀ p∈S,p.Prime/\∃ m∈Icc 1 M,(a:ZMod p)^m=1):2^S.card<=(2*a.natAbs)^(M*M):=by
 classical
 let N:=∏ m∈Icc 1 M,(a^m-1).natAbs
 have hNz:0 < N:=by
   apply Finset.prod_pos
   intro m hm
   apply Int.natAbs_pos.mpr
   intro he
   have hh:=congrArg Int.natAbs (sub_eq_zero.mp he)
   rw [Int.natAbs_pow] at hh
   exact (one_lt_pow₀ ha (by have:=(mem_Icc.mp hm).1;omega)).ne' hh
 have hs:S⊆N.primeFactors:=by
   intro p hp
   obtain ⟨hpp,m,hm,hpow⟩:=hS p hp
   apply Nat.mem_primeFactors.mpr
   refine ⟨hpp,?_,hNz.ne'⟩
   apply dvd_trans _ (Finset.dvd_prod_of_mem _ hm)
   have hz:((a^m-1:ℤ):ZMod p)=0:=by push_cast;rw [hpow,sub_self]
   exact_mod_cast (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))
 calc
   2^S.card=∏ _∈S,2:=by simp
   _<=∏ p∈S,p:=Finset.prod_le_prod' (fun p hp=>(hS p hp).1.two_le)
   _<=∏ p∈N.primeFactors,p:=Finset.prod_le_prod_of_subset_of_one_le' hs
     (fun p hp _=>(Nat.mem_primeFactors.mp hp).1.one_le)
   _<=N:=Nat.le_of_dvd hNz (Nat.prod_primeFactors_dvd N)
   _<=∏ _∈Icc 1 M,(2*a.natAbs)^M:=by
     apply Finset.prod_le_prod'
     intro m hm
     obtain ⟨hm1,hmM⟩:=mem_Icc.mp hm
     have ham:1<=a.natAbs^m:=Nat.one_le_pow _ _ (by omega)
     calc
       _<=a.natAbs^m+1:=by simpa [Int.natAbs_pow] using Int.natAbs_sub_le (a^m) 1
       _<=2^m*a.natAbs^m:=by
         have ht:2<=(2:ℕ)^m:=by simpa using (Nat.pow_le_pow_right (by decide:0 < 2) hm1)
         nlinarith
       _=(2*a.natAbs)^m:=(mul_pow ..).symm
       _<=_:=Nat.pow_le_pow_right (by omega) hmM
   _=_:=by simp [<- pow_mul]
open Filter Real
open scoped Topology
noncomputable def qdo (a:ℤ) (x:ℕ):Finset ℕ:=by
 classical
 exact x.primesLE.filter fun p=>∃ q:Nat.Primes,
  √(x:ℝ)*(log x)^2 < q.val/\q.val∣p-1/\(a:ZMod p)^((p-1)/q.val)=1
lemma qoq (a:ℤ) (ha:1 < a.natAbs) {x:ℕ} (hx:1 < x):((qdo a x).card:ℝ)*log 2 <= (x:ℝ)/(log x)^4*log (2*(a.natAbs:ℝ)):=by
 let M:=⌊√(x:ℝ)/(log x)^2⌋₊
 have hx':1 < (x:ℝ):=by exact_mod_cast hx
 have hl:=log_pos hx'
 have hroot:=Real.sqrt_pos.mpr (zero_lt_one.trans hx')
 have hf:=ql1 a ha M (qdo a x) (by
   intro p hp
   classical
   obtain ⟨hp,q,hq,hd,he⟩:=Finset.mem_filter.mp hp
   obtain ⟨hle,hprime⟩:=Nat.mem_primesLE.mp hp
   have hm:0 < p-1:=Nat.sub_pos_of_lt hprime.one_lt
   have hq':(0:ℝ) < q.val:=by exact_mod_cast q.property.pos
   let m:=(p-1)/q.val
   refine ⟨hprime,m,Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm hd) q.property.pos,?_⟩,he⟩
   apply Nat.le_floor
   have hmx:(m:ℝ)*q.val<=x:=by
     exact_mod_cast (Nat.div_mul_cancel hd).le.trans (Nat.sub_le _ _ |>.trans hle)
   have hm0:(0:ℝ)<=m:=Nat.cast_nonneg _
   have hmt:=(mul_le_mul_of_nonneg_left hq.le hm0).trans hmx
   apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
   apply (le_of_mul_le_mul_right (a:=√(x:ℝ)) (by
     calc
       (m:ℝ)*(log x)^2*√(x:ℝ)=(m:ℝ)*(√(x:ℝ)*(log x)^2):=by ring
       _<=_:=hmt
       _=√(x:ℝ)*√(x:ℝ):=(Real.mul_self_sqrt (by positivity)).symm) hroot))
 have hf':(2:ℝ)^(qdo a x).card<=(2*(a.natAbs:ℝ))^(M*M):=by exact_mod_cast hf
 have hh:=Real.log_le_log (by positivity) hf'
 rw [Real.log_pow,Real.log_pow] at hh
 apply hh.trans
 have ha':1 < (a.natAbs:ℝ):=by exact_mod_cast ha
 apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
 rw [Nat.cast_mul]
 have hM:(M:ℝ)<=√(x:ℝ)/(log x)^2:=Nat.floor_le (by positivity)
 calc
   _<=(√(x:ℝ)/(log x)^2)*(√(x:ℝ)/(log x)^2) :=
     mul_self_le_mul_self (Nat.cast_nonneg _) hM
   _=_:=by rw [div_mul_div_comm,Real.mul_self_sqrt (by positivity)];ring
lemma qiu:∀ᶠ x:ℕ in atTop, (x:ℝ)*(log 2/2)<=(x.primeCounting:ℝ)*log x:=by
 have hc:0 < log 2/4:=by positivity
 have ht:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
 filter_upwards [ht.eventually (Real.isLittleO_log_id_atTop.bound hc),eventually_gt_atTop 1] with x hb hx
 have hx':1 < (x:ℝ):=by exact_mod_cast hx
 have h:=(div_le_iff₀ (Real.log_pos hx')).mp (Chebyshev.pi_ge x)
 change ‖log ((x:ℝ)+1)‖<=(log 2/4)*‖(x:ℝ)+1‖ at hb
 rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0<=(x:ℝ)+1 by positivity)] at hb
 have hh:=(le_abs_self _).trans hb
 nlinarith [mul_nonneg (sub_nonneg.mpr hx'.le) (Real.log_nonneg (by norm_num:1<=(2:ℝ)))]
lemma qnb (a:ℤ) (ha:1 < a.natAbs) (ε:ℝ) (hε:0 < ε):∀ᶠ x:ℕ in atTop,((qdo a x).card:ℝ)/x.primeCounting < ε:=by
 let A:=log (2*(a.natAbs:ℝ))
 let c:=log 2/2
 have hc:0 < c:=by dsimp [c];positivity
 have hL:=(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
 have hlim:Tendsto (fun n:ℕ=>A/(log (n:ℝ))^3) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide:3≠0)).comp hL)
 filter_upwards [qiu,eventually_gt_atTop 1,
  hlim.eventually_lt_const (mul_pos (mul_pos hε hc) (Real.log_pos (by norm_num:1 < (2:ℝ))))] with x hp hx ht
 have hx':1 < (x:ℝ):=by exact_mod_cast hx
 have hl:=Real.log_pos hx'
 have hpc:0 < (x.primeCounting:ℝ):=by
  by_contra! hn
  exact (mul_pos (zero_lt_one.trans hx') hc).not_ge (hp.trans (mul_nonpos_of_nonpos_of_nonneg hn hl.le))
 rw [div_lt_iff₀ hpc]
 apply (mul_lt_mul_iff_left₀ (mul_pos hl (Real.log_pos (by norm_num:1 < (2:ℝ))))).mp
 have h3:=(div_lt_iff₀ (pow_pos hl 3)).mp ht
 have h4:=(le_div_iff₀ (pow_pos hl 4)).mp (show ((qdo a x).card:ℝ)*log 2 <=
  ((x:ℝ)*A)/(log x)^4 by simpa only [div_mul_eq_mul_div] using qoq a ha hx)
 have ht':=mul_lt_mul_of_pos_left h3 (zero_lt_one.trans hx')
 have hscaled:((qdo a x).card:ℝ)*log 2*log x < (x:ℝ)*c*ε*log 2:=by
  apply (mul_lt_mul_iff_left₀ (pow_pos hl 3)).mp
  nlinarith only [h4,ht']
 have hp':=mul_le_mul_of_nonneg_right hp (show 0<=ε*log 2 by positivity)
 dsimp [c] at hscaled
 nlinarith only [hscaled,hp']
end OMA.H0
namespace OMA.H0
open Complex MeasureTheory Set Filter Topology Metric
lemma qi3 {f:ℂ->ℂ} {z₀ z:ℂ} {M R r:ℝ} (hR:0 < R) (hrR:r < R) (hf:DifferentiableOn ℂ f (Metric.ball z₀ R)) (hre:∀ w∈Metric.ball z₀ R,(f w).re<=M) (hz:‖z-z₀‖<=r):‖f z-f z₀‖<=(2*r/(R-r))*(M-(f z₀).re):=by
 have hz_ball:z-z₀∈Metric.ball (0:ℂ) R:=by
   rw [Metric.mem_ball,dist_zero_right]
   exact lt_of_le_of_lt hz hrR
 have hz₀_mem:z₀∈Metric.ball z₀ R:=Metric.mem_ball_self hR
 have hA_nonneg:0<=M-(f z₀).re:=sub_nonneg.mpr (hre z₀ hz₀_mem)
 set g:ℂ->ℂ:=fun w=>f (z₀+w)-f z₀
 have hg_diff:DifferentiableOn ℂ g (Metric.ball (0:ℂ) R):=by
   refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
     (differentiableOn_const (f z₀))
   intro w hw
   simpa [Metric.mem_ball,dist_eq_norm] using hw
 have hg0:g 0=0:=by simp [g]
 have hε:∀ ε:ℝ,0 < ε →
     ‖f z-f z₀‖<=(2*r/(R-r))*(M-(f z₀).re+ε):=by
   intro ε hε0
   have hM':0 < M-(f z₀).re+ε:=by linarith
   have hmaps:Set.MapsTo g (Metric.ball (0:ℂ) R) {w:ℂ | w.re<=M-(f z₀).re+ε}:=by
     intro w hw
     have hw':z₀+w∈Metric.ball z₀ R:=by
       rw [Metric.mem_ball,dist_zero_right] at hw
       rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
       exact hw
     show (f (z₀+w)-f z₀).re<=M-(f z₀).re+ε
     rw [Complex.sub_re]
     linarith [hre (z₀+w) hw']
   have hbc:=Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
   have hgz:g (z-z₀)=f z-f z₀:=by simp [g]
   rw [hgz] at hbc
   have hmono:2*(M-(f z₀).re+ε)*‖z-z₀‖/(R - ‖z-z₀‖) <=
       (2*r/(R-r))*(M-(f z₀).re+ε):=by
     have hden1:0 < R - ‖z-z₀‖:=by linarith
     have hden2:0 < R-r:=by linarith
     have h1:‖z-z₀‖/(R - ‖z-z₀‖)<=r/(R-r):=by
       rw [div_le_div_iff₀ hden1 hden2]
       nlinarith [norm_nonneg (z-z₀)]
     have h2:=mul_le_mul_of_nonneg_left h1 (by linarith:0<=2*(M-(f z₀).re+ε))
     linarith [show 2*(M-(f z₀).re+ε)*(‖z-z₀‖/(R - ‖z-z₀‖)) =
         2*(M-(f z₀).re+ε)*‖z-z₀‖/(R - ‖z-z₀‖) by ring,
       show 2*(M-(f z₀).re+ε)*(r/(R-r)) =
         (2*r/(R-r))*(M-(f z₀).re+ε) by ring]
   exact hbc.trans hmono
 by_contra hlt
 push Not at hlt
 set gap:ℝ:=‖f z-f z₀‖ - (2*r/(R-r))*(M-(f z₀).re)
 have hgap:0 < gap:=sub_pos.mpr hlt
 have hr_nonneg:0<=r:=le_trans (norm_nonneg (z-z₀)) hz
 have hcoeff_nonneg:0<=2*r/(R-r):=div_nonneg (by linarith) (by linarith)
 set ε:ℝ:=gap/(2*(2*r/(R-r)+1))
 have hε0:0 < ε:=by positivity
 have hbd:=hε ε hε0
 have hmul:(2*r/(R-r))*ε<=gap/2:=by
   dsimp only [ε]
   have hden:0 < 2*(2*r/(R-r)+1):=by positivity
   rw [mul_div_assoc',div_le_div_iff₀ hden two_pos]
   nlinarith
 linarith [show (2*r/(R-r))*(M-(f z₀).re+ε) =
     (2*r/(R-r))*(M-(f z₀).re)+(2*r/(R-r))*ε by ring]
lemma qjc {h:ℂ->ℂ} {s₀:ℂ} {r:ℝ} (hr:0 < r) (hh:DifferentiableOn ℂ h (Metric.ball s₀ r)) (hnz:∀ z∈Metric.ball s₀ r,h z≠0):∃ L:ℂ->ℂ,L s₀=0 /\ (∀ z∈Metric.ball s₀ r,HasDerivAt L (deriv h z/h z) z) /\ (∀ z∈Metric.ball s₀ r,cexp (L z)=h z/h s₀):=by
 set H:ℂ->ℂ:=fun z=>deriv h z/h z
 have hH_diff:DifferentiableOn ℂ H (Metric.ball s₀ r) :=
   (hh.deriv Metric.isOpen_ball).div hh hnz
 obtain ⟨L,hL0,hL_deriv⟩:=hH_diff.isExactOn_ball.with_val_at s₀ 0
 refine ⟨L,hL0,hL_deriv,fun z hz=>?_⟩
 set q:ℂ->ℂ:=fun w=>h w*cexp (-L w)
 have hq_deriv:∀ w∈Metric.ball s₀ r,HasDerivAt q 0 w:=by
   intro w hw
   have hh_at:HasDerivAt h (deriv h w) w :=
     (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
   have hL_at:HasDerivAt L (deriv h w/h w) w:=hL_deriv w hw
   have hexp:HasDerivAt (fun x=>cexp (-L x)) (cexp (-L w)*-(deriv h w/h w)) w :=
     hL_at.neg.cexp
   refine (hh_at.mul hexp).congr_deriv ?_
   have hne:=hnz w hw
   field_simp [hne]
   ring
 have hq_const:q z=q s₀:=by
   have hconv:Convex ℝ (Metric.ball s₀ r):=convex_ball s₀ r
   refine hconv.is_const_of_fderivWithin_eq_zero
     (fun w hw=>((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
     hz (Metric.mem_ball_self hr)
   intro w hw
   rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
     ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
   simp
 have hqs₀:q s₀=h s₀:=by simp [q,hL0]
 have hhz₀:h s₀≠0:=hnz s₀ (Metric.mem_ball_self hr)
 rw [hqs₀] at hq_const
 dsimp only [q] at hq_const
 have hmul:h z=h s₀*cexp (L z):=by
   calc h z=(h z*cexp (-L z))*cexp (L z):=by
         rw [mul_assoc,<- Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
     _=h s₀*cexp (L z):=by rw [hq_const]
 rw [hmul,mul_div_cancel_left₀ _ hhz₀]
lemma qkm {h:ℂ->ℂ} {c z:ℂ} {M R e:ℝ} (he:0 < e) (hR:0 < R) (hz:dist z c<=R-2*e) (hd:DifferentiableOn ℂ h (ball c R)) (hn:∀ w∈ball c R,h w≠0) (hM:∀ w∈ball c R,Real.log ‖h w/h c‖<=M):‖deriv h z/h z‖<=2*R*M/e^2:=by
 obtain ⟨L,h0,hL,heq⟩:=qjc hR hd hn
 have hLd:DifferentiableOn ℂ L (ball c R) :=
  fun w hw=>(hL w hw).differentiableAt.differentiableWithinAt
 have hre (w:ℂ) (hw:w∈ball c R):(L w).re<=M:=by
  simpa only [<- heq w hw,Complex.norm_exp,Real.log_exp] using hM w hw
 have hM0:0<=M:=by simpa only [h0,zero_re] using hre c (mem_ball_self hR)
 have hsub:closedBall z e⊆ball c R:=by
  intro w hw
  rw [mem_ball]
  linarith [dist_triangle w z c,mem_closedBall.mp hw]
 have hbound (w:ℂ) (hw:w∈sphere z e):‖L w‖<=2*R*M/e:=by
  have hw':‖w-c‖<=R-e:=by
   rw [<- dist_eq_norm]
   linarith [dist_triangle w z c,mem_sphere.mp hw]
  have hh:=qi3 hR (by linarith:R-e < R) hLd hre hw'
  rw [h0,sub_zero,zero_re,sub_zero,sub_sub_cancel] at hh
  apply hh.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM0) he.le
 have hh:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le he (hLd.diffContOnCl_ball hsub) hbound
 rw [(hL _ (hsub (mem_closedBall_self he.le))).deriv] at hh
 simpa only [div_div,pow_two] using hh
end OMA.H0
namespace OMA.H0
open Complex Set MeasureTheory Filter
open scoped Topology
noncomputable def z7 (x:ℝ):ℂ:=(Ioc 0 1).indicator (fun t:ℝ=>(1-(t:ℂ))^2) x
noncomputable def vp (s:ℂ):=2/(s*(s+1)*(s+2))
lemma qoh {s:ℂ} (hs:0 < s.re):HasMellin z7 s (vp s):=by
 have h0:=hasMellin_one_Ioc hs
 have h1:=hasMellin_cpow_Ioc 1 (s:=s) (by simp;linarith)
 have h2:=hasMellin_cpow_Ioc 2 (s:=s) (by norm_num;linarith)
 have hsm:=hasMellin_const_smul h1.1 (2:ℂ)
 have hsub:=hasMellin_sub h0.1 hsm.1
 have h:=hasMellin_add hsub.1 h2.1
 rw [hsub.2,h0.2,hsm.2,h1.2,h2.2] at h
 convert h using 1 <;> first | rfl | skip
 . funext t
   by_cases ht:t∈Ioc (0:ℝ) 1
   . simp [z7,ht,smul_eq_mul];ring
   . simp [z7,ht]
 . have ha:s≠0:=ne_zero_of_re_pos hs
   have hb:s+1≠0:=ne_zero_of_re_pos (by simp;linarith)
   have hc:s+2≠0:=ne_zero_of_re_pos (by simp;linarith)
   simp only [vp,smul_eq_mul]
   field_simp
   ring
lemma rieszKernel_integrable:VerticalIntegrable vp 2:=by
 let z (y:ℝ):=(2:ℂ)+(y:ℂ)*I
 have hz (y:ℝ):(z y).re=2:=by simp [z]
 have hn (y:ℝ) (k:ℕ):z y+k≠0 :=
   ne_zero_of_re_pos (by simp [hz];positivity)
 apply integrable_inv_one_add_sq.mono'
 . apply Continuous.aestronglyMeasurable
   unfold vp
   apply Continuous.div continuous_const (by fun_prop)
   intro y
   exact mul_ne_zero (mul_ne_zero (ne_zero_of_re_pos (by simp)) (by simpa [z] using hn y 1))
     (by simpa [z] using hn y 2)
 . apply Filter.Eventually.of_forall
   intro t
   change ‖2/(z t*(z t+1)*(z t+2))‖<=_
   have hs (k:ℕ):‖z t+k‖^2=(2+(k:ℝ))^2+t^2:=by
     simp [Complex.sq_norm,Complex.normSq_apply,z]
     ring
   have hs0:‖z t‖^2=4+t^2:=by convert hs 0 using 1 <;> norm_num
   have e1:=hs 1
   have e2:=hs 2
   norm_num at e1 e2
   have hs1:‖z t‖<=‖z t+1‖:=(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
   have hs2:2<=‖z t+2‖:=(sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp (by nlinarith [sq_nonneg t])
   have hp:0 < ‖z t‖:=norm_pos_iff.mpr (ne_zero_of_re_pos (by rw [hz];norm_num))
   have hp1:=hp.trans_le hs1
   have hp2:0 < ‖z t+2‖:=lt_of_lt_of_le (by norm_num:(0:ℝ)<2) hs2
   rw [norm_div,norm_ofNat,norm_mul,norm_mul,<- one_div,
     div_le_div_iff₀ (by positivity) (by positivity),one_mul]
   calc
     _<=(‖z t‖*‖z t‖)*2:=by nlinarith
     _<=_:=mul_le_mul (mul_le_mul_of_nonneg_left hs1 hp.le) hs2 (by norm_num) (by positivity)
lemma qoy {x:ℝ} (hx:0 < x):mellinInv 2 vp x=z7 x:=by
 have hd (t:ℝ):mellin z7 ((2:ℝ)+(t:ℂ)*I)=vp ((2:ℝ)+(t:ℂ)*I) :=
   (qoh (by simp)).2
 have hi:VerticalIntegrable (mellin z7) 2:=by
   exact rieszKernel_integrable.congr (.of_forall fun t=>(hd t).symm)
 have hct:ContinuousAt z7 x:=by
   have H:Continuous (fun t:ℝ=>((max (1-t) 0:ℝ):ℂ)^2):=by fun_prop
   apply H.continuousAt.congr_of_eventuallyEq
   filter_upwards [lt_mem_nhds hx] with t ht
   by_cases h:t<=1
   . simp [z7,ht,h]
   . simp [z7,h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
 simpa only [mellinInv,hd] using mellinInv_mellin_eq 2 z7 hx
   (qoh (by norm_num:0 < ((2:ℝ):ℂ).re)).1 hi hct
end OMA.H0
namespace OMA.H0
open Finset
noncomputable def qah (f:ℕ->ℝ) (N:ℕ) :=
 ∑ n∈Icc 1 N,f n*(1-(n:ℝ)/N)^2
lemma qn6 (f:ℕ->ℝ) (hf:∀ n,0<=f n) {x:ℕ} (hx:0 < x):∑ n∈Icc 1 x,f n<=4*qah f (2*x):=by
 have hx':0 < (x:ℝ):=by exact_mod_cast hx
 calc
   _<=∑ n∈Icc 1 x,4*(f n*(1-(n:ℝ)/(2*x))^2):=by
     apply sum_le_sum
     intro n hn
     have hn':(n:ℝ)<=x:=by exact_mod_cast (mem_Icc.mp hn).2
     have hfrac:(n:ℝ)/(2*x)<=1/2:=(div_le_iff₀ (by positivity)).mpr (by linarith)
     have hsq:=(sq_le_sq₀ (by norm_num:(0:ℝ)<=1/2) (by linarith:0<=1-(n:ℝ)/(2*x))).mpr
       (by linarith:1/2<=1-(n:ℝ)/(2*x))
     nlinarith [mul_le_mul_of_nonneg_left hsq (hf n)]
   _<=∑ n∈Icc 1 (2*x),4*(f n*(1-(n:ℝ)/(2*x))^2):=by
     exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega)) (fun n _ _=>by
       have:=hf n
       positivity)
   _=_:=by simp [qah,mul_sum]
end OMA.H0
noncomputable section
namespace OMA.H0
open Complex NumberField NumberField.InfinitePlace OMA.R0
open scoped NumberField
variable (K:Type) [Field K] [NumberField K]
lemma qm5 {s:ℂ} (hs:s.re=-(1/2:ℝ)):‖vm K (1-s)‖=‖vm K s‖*(discr K).natAbs * (‖s‖/(2*Real.pi))^nrRealPlaces K * (‖s‖/(2*Real.pi)*(‖s+1‖/(2*Real.pi)))^nrComplexPlaces K:=by
 obtain ⟨hr,hc⟩:=ql5 hs
 simp only [vm,norm_mul,norm_pow,hr,hc,mul_pow,norm_exp,mul_re,ofReal_re,
  ofReal_im,mul_zero,sub_zero,sub_re,one_re,hs]
 have hD:0 < ((discr K).natAbs:ℝ):=by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 rw [show (1 - -(1/2:ℝ))*(Real.log (discr K).natAbs/2) =
  (-(1/2:ℝ))*(Real.log (discr K).natAbs/2)+Real.log (discr K).natAbs by ring,
  Real.exp_add,Real.exp_log hD]
 ring
lemma qoo {s:ℂ} (hs:s.re=-(1/2:ℝ)):‖q5 K s‖=‖s-1‖*‖dedekindZeta K (1-s)‖*(discr K).natAbs * (‖s‖/(2*Real.pi))^nrRealPlaces K * (‖s‖/(2*Real.pi)*(‖s+1‖/(2*Real.pi)))^nrComplexPlaces K:=by
 have hp:1 < (1-s).re:=by rw [sub_re,one_re,hs];norm_num
 have hA:vm K s≠0:=by
  intro hz
  have H:=qm5 K hs
  rw [hz,norm_zero,zero_mul,zero_mul,zero_mul,norm_eq_zero] at H
  exact qce K (zero_lt_one.trans hp) H
 have he:=(v8 K).reflect s
 rw [(v8 K).series _ hp] at he
 have h0:s≠0:=fun e=>by simp [e] at hs
 have hf:q5 K s=(s-1)*dedekindZeta K (1-s)*vm K (1-s)/(vm K s):=by
  rw [q5,<- he]
  have h:=qer K s
  field_simp [hA] at h ⊢
  linear_combination (s-1)*dedekindZeta K (1-s)*vm K (1-s)*h
 rw [hf,norm_div,norm_mul,norm_mul,qm5 K hs]
 field_simp [norm_ne_zero_iff.mpr hA]
end OMA.H0
namespace OMA.H0
open Complex NumberField NumberField.InfinitePlace OMA.R0
open scoped NumberField
lemma qmo (K:Type) [Field K] [NumberField K] {s:ℂ} (hs:s.re=-(1/2:ℝ)\/s.re=7/2):‖q5 K s‖<=Real.exp (vf*Module.finrank ℚ K) * (discr K).natAbs*‖s+2‖^(Module.finrank ℚ K+1):=by
 let B:=Real.exp (vf*Module.finrank ℚ K)
 have hz {w:ℂ} (hw:3/2<=w.re):‖dedekindZeta K w‖<=B:=by
   have h:=(le_abs_self _).trans (qgr K hw)
   exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (L0.qfp K (by linarith)))).mp h
 let d:=‖s+2‖
 have hD:1<=((discr K).natAbs:ℝ):=by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K))
 have hnorm (a:ℝ):‖s+(a:ℂ)‖^2=(s.re+a)^2+s.im^2:=by
   rw [Complex.sq_norm,Complex.normSq_apply]
   simp [pow_two]
 have hd:1<=d:=by
   have h:=Complex.abs_re_le_norm (s+2)
   simp only [add_re,re_ofNat] at h
   rcases hs with h' | h' <;> dsimp [d] <;> linarith [(le_abs_self _).trans h]
 have hsd:‖s-1‖<=d:=by
   apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
   have h:=hnorm (-1)
   simp only [ofReal_neg,ofReal_one,<- sub_eq_add_neg] at h
   have h':=hnorm 2
   norm_num only [ofReal_ofNat] at h'
   change ‖s-1‖^2<=‖s+2‖^2
   rw [h,h']
   rcases hs with e | e <;> norm_num [e]
 rcases hs with h | h
 . have hdiv (a:ℝ) (ha:a=0\/a=1):‖s+(a:ℂ)‖/(2*Real.pi)<=d:=by
     have h':‖s+(a:ℂ)‖<=d:=by
       apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
       have h0:=hnorm a
       have h2:=hnorm 2
       norm_num only [ofReal_ofNat] at h2
       change ‖s+(a:ℂ)‖^2<=‖s+2‖^2
       rw [h0,h2,h]
       rcases ha with rfl | rfl <;> norm_num
     exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans h'
   have h0:‖s‖/(2*Real.pi)<=d:=by simpa using hdiv 0 (Or.inl rfl)
   have h1:‖s+1‖/(2*Real.pi)<=d:=by simpa using hdiv 1 (Or.inr rfl)
   rw [qoo K h]
   change _<=B*_*d^_
   rw [<- card_add_two_mul_card_eq_rank,pow_succ,pow_add,pow_mul,pow_two]
   calc
     _<=d*B*(discr K).natAbs*d^nrRealPlaces K *
         ((d*d)^nrComplexPlaces K):=by
           gcongr
           exact hz (by simp [h];norm_num)
     _=_:=by ring
 . have hne:s≠1:=fun e=>by norm_num [e] at h
   rw [qhw K hne,(qd0 K).2 s (by linarith),norm_mul]
   change _<=B*_*d^_
   have hp:d<=d^(Module.finrank ℚ K+1):=by
     simpa using (pow_le_pow_right₀ hd (show 1<=Module.finrank ℚ K+1 by omega))
   calc
     _<=d^(Module.finrank ℚ K+1)*B:=by
       exact mul_le_mul (hsd.trans hp) (hz (by linarith)) (norm_nonneg _) (by positivity)
     _<=_:=by
       have:=mul_le_mul_of_nonneg_left hD (Real.exp_pos (vf*Module.finrank ℚ K)).le
       dsimp [B] at *
       nlinarith [mul_le_mul_of_nonneg_right this (pow_nonneg (norm_nonneg (s+2)) (Module.finrank ℚ K+1))]
end OMA.H0
end
