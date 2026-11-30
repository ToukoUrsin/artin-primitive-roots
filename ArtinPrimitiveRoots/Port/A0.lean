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

Part used: `L0.qhc` and namespace `OMA.A0` up to the prime ideal theorem `qkb`.
Changes, made on 29 and 30 November 2026: ported to Lean 4.36.0 and Mathlib fc4f59e5, and split into
the files of this directory; proofs were repaired where the port required it.
Changes Copyright 2026 Touko Ursin. This file is released under the Apache
License, Version 2.0; see the LICENSE and NOTICE files.
-/
import ArtinPrimitiveRoots.Port.H0c

-- the ported proofs were written for a larger default budget
set_option maxHeartbeats 1600000

noncomputable section
namespace L0
open NumberField Ideal Filter Polynomial
open scoped Topology Classical Pointwise
lemma qhc (K:Type*) [Field K] [NumberField K] (p:ℕ) (hp:p.Prime) (S:Prop) (hS:∀ P:(Ideal.span {(p:ℤ)}).primesOver (𝓞 K),S<->absNorm P.val=p) (hu:∀ P:(Ideal.span {(p:ℤ)}).primesOver (𝓞 K),P.val.ramificationIdx ℤ=1):qh K p=if S then (Module.finrank ℚ K:ℝ)*Real.log p else 0:=by
 have:Fact p.Prime:=⟨hp⟩
 let B:=(Ideal.span {(p:ℤ)}).primesOver (𝓞 K)
 let T:={u:q8 K × ℕ // vd K u=p}
 have hN (u:T):absNorm u.val.1.val=p/\u.val.2+1=1:=hp.pow_eq_iff.mp u.property
 let inc (u:T):B :=
   ⟨u.val.1.val,u.val.1.property.1,by
     have h:=qel K u.val
     rw [u.property,hp.minFac_eq] at h
     exact (congrArg (fun m:ℕ=>u.val.1.val.LiesOver (Ideal.span {(m:ℤ)})) h).mpr
       (Int.liesOver_span_absNorm u.val.1.val)⟩
 have hn (P:B):P.val≠⊥ :=
   Ideal.absNorm_eq_zero_iff.not.mp ((Ideal.pow_inertiaDeg p P.val) ▸ pow_ne_zero _ hp.ne_zero)
 by_cases hs:S
 . let e:T ≃ B:={
     toFun:=inc
     invFun:=fun P=>⟨(⟨P.val,P.property.1,hn P⟩,0),by
       change absNorm P.val^(0+1)=p
       simpa using (hS P).mp hs⟩
     left_inv:=fun u=>by
       apply Subtype.ext
       apply Prod.ext
       . rfl
       . exact (Nat.add_right_cancel ((hN u).2:u.val.2+1=0+1)).symm
     right_inv:=fun _=>rfl }
   have hcard:Nat.card B=Module.finrank ℚ K:=by
     let:Fintype B:=inferInstanceAs (Fintype ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)))
     have h:=sum_ramification_inertia_eq_finrank (Ideal.span {(p:ℤ)}) (𝓞 K)
     have hf (P:B):P.val.inertiaDeg ℤ=1 :=
       (hp.pow_eq_iff.mp ((Ideal.pow_inertiaDeg p P.val).trans ((hS P).mp hs))).2
     simpa only [hu,hf,mul_one,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
       RingOfIntegers.rank,Nat.card_eq_fintype_card] using h
   rw [if_pos hs,qh]
   change (∑' u:T,Real.log (absNorm u.val.1.val))=_
   simp only [(hN _).1,tsum_const,nsmul_eq_mul,Nat.card_congr e,hcard]
 . have:IsEmpty T:=⟨fun u=>hs ((hS (inc u)).mpr (hN u).1)⟩
   rw [if_neg hs]
   exact tsum_empty (f:=fun u:T=>Real.log (absNorm u.val.1.val))
end L0
end
noncomputable section
namespace OMA.A0
open Filter Finset Real NumberField Polynomial Ideal
open scoped Classical Topology NumberField
def qd2 (f:ℕ->ℝ) (N:ℕ):ℝ :=
 ∑ n∈Icc 1 N,f n*((N:ℝ)-n)^2
lemma qpu (f:ℕ->ℝ) {N:ℕ} (hN:1<=N):qd2 f N=(N:ℝ)^2*OMA.H0.qah f N:=by
 have hN0:(N:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 simp only [qd2,OMA.H0.qah,mul_sum]
 refine sum_congr rfl fun n _=>?_
 field_simp [hN0]
lemma qit (f:ℕ->ℝ) (hf:∀ n,0<=f n) (N H:ℕ):2*(H:ℝ)^2*(∑ n∈Icc 1 N,f n) <= qd2 f (N+2*H)-2*qd2 f (N+H)+qd2 f N /\ qd2 f (N+2*H)-2*qd2 f (N+H)+qd2 f N <= 2*(H:ℝ)^2*(∑ n∈Icc 1 (N+2*H),f n):=by
 let w (M n:ℕ):ℝ:=if n<=M then ((M:ℝ)-n)^2 else 0
 have hT (M:ℕ) (hM:M<=N+2*H) :
     qd2 f M=∑ n∈Icc 1 (N+2*H),f n*w M n:=by
   rw [qd2,<- sum_subset (Icc_subset_Icc_right hM)]
   . refine sum_congr rfl fun n hn=>?_
     simp [w,(mem_Icc.mp hn).2]
   . intro n hn hnm
     have hgt:¬ n<=M:=fun h=>hnm (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,h⟩)
     simp [w,hgt]
 have hdiff:qd2 f (N+2*H)-2*qd2 f (N+H)+qd2 f N =
     ∑ n∈Icc 1 (N+2*H),f n*(w (N+2*H) n-2*w (N+H) n+w N n):=by
   rw [hT (N+2*H) le_rfl,hT (N+H) (by omega),hT N (by omega),mul_sum,<- sum_sub_distrib,
     <- sum_add_distrib]
   refine sum_congr rfl fun n _=>by ring
 let Δ (n:ℕ):ℝ:=w (N+2*H) n-2*w (N+H) n+w N n
 have hΔ_eq (n:ℕ) (hn:n<=N):Δ n=2*(H:ℝ)^2:=by
   have h1:n<=N+H:=by omega
   have h2:n<=N+2*H:=by omega
   simp only [Δ,w,hn,h1,h2,↓reduceIte]
   push_cast;ring
 have hΔ_bounds (n:ℕ) (hn:n<=N+2*H):0<=Δ n/\Δ n<=2*(H:ℝ)^2:=by
   by_cases h1:n<=N
   . rw [hΔ_eq n h1];exact ⟨by positivity,le_rfl⟩
   . by_cases h2:n<=N+H
     . simp only [Δ,w,hn,h2,h1,↓reduceIte,add_zero]
       have hval:(((N+2*H:ℕ):ℝ)-n)^2-2*(((N+H:ℕ):ℝ)-n)^2 =
           2*(H:ℝ)^2-((n:ℝ)-N)^2:=by push_cast;ring
       rw [hval]
       have hle:((n:ℝ)-N)<=H:=by
         have:(n:ℝ)<=(N:ℝ)+H:=by exact_mod_cast h2
         linarith
       have hnn:0<=((n:ℝ)-N):=by
         have:(N:ℝ)<=n:=by exact_mod_cast (show N<=n by omega)
         linarith
       have hsq:((n:ℝ)-N)^2<=(H:ℝ)^2:=by nlinarith
       exact ⟨by nlinarith,by nlinarith [sq_nonneg ((n:ℝ)-N)]⟩
     . simp only [Δ,w,hn,h2,h1,↓reduceIte,mul_zero,sub_zero,add_zero]
       have hnn:0<=(((N+2*H:ℕ):ℝ)-n):=by
         have:(n:ℝ)<=(N+2*H:ℕ):=by exact_mod_cast hn
         linarith
       have hle:(((N+2*H:ℕ):ℝ)-n)<=H:=by
         have:(N+H:ℕ)<=n:=by omega
         have:(N:ℝ)+H<=n:=by exact_mod_cast this
         push_cast;linarith
       have hsq:(((N+2*H:ℕ):ℝ)-n)^2<=(H:ℝ)^2:=by nlinarith
       exact ⟨sq_nonneg _,by nlinarith⟩
 rw [hdiff]
 constructor
 . calc 2*(H:ℝ)^2*(∑ n∈Icc 1 N,f n)
       = ∑ n∈Icc 1 N,f n*Δ n:=by
         rw [mul_sum]
         refine sum_congr rfl fun n hn=>by rw [hΔ_eq n (mem_Icc.mp hn).2];ring
     _<=∑ n∈Icc 1 (N+2*H),f n*Δ n :=
         sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) fun n hn _ =>
           mul_nonneg (hf n) (hΔ_bounds n (mem_Icc.mp hn).2).1
 . calc ∑ n∈Icc 1 (N+2*H),f n*Δ n
       <= ∑ n∈Icc 1 (N+2*H),f n*(2*(H:ℝ)^2) :=
         sum_le_sum fun n hn=>mul_le_mul_of_nonneg_left (hΔ_bounds n (mem_Icc.mp hn).2).2 (hf n)
     _=2*(H:ℝ)^2*(∑ n∈Icc 1 (N+2*H),f n):=by rw [<- sum_mul,mul_comm]
lemma qkb (K:Type) [Field K] [NumberField K] (hRH:ERH.ExtendedRiemannHypothesis K):Tendsto (fun N:ℕ=>(∑ n∈Icc 1 N,L0.qh K n)/N) atTop (𝓝 1):=by
 let f:=L0.qh K
 let E:=OMA.H0.v4 K (1/4)
 have hE:0<=E:=by
   have hd:0<=Real.log (discr K).natAbs:=Real.log_nonneg (by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
   dsimp [E,OMA.H0.v4];positivity
 let Err (M:ℕ):ℝ:=(M:ℝ)^2+(M:ℝ)^2*(M:ℝ)^(3/4:ℝ)*E
 have hErr_mono {a b:ℕ} (hab:a<=b):Err a<=Err b:=by
   have h:(a:ℝ)<=b:=Nat.cast_le.mpr hab
   dsimp [Err]
   gcongr
 have hT_abs {M:ℕ} (hM:1<=M):|qd2 f M-(M:ℝ)^3/3|<=Err M:=by
   have hbd:=OMA.H0.qhf K hRH (δ:=1/4) (by norm_num) le_rfl hM
   rw [show (1/2+1/4:ℝ)=3/4 by norm_num] at hbd
   have hM0:0<=(M:ℝ)^2:=sq_nonneg _
   have h1:=mul_le_mul_of_nonneg_left hbd.1 hM0
   have h2:=mul_le_mul_of_nonneg_left hbd.2 hM0
   rw [<- qpu f hM] at h1 h2
   rw [abs_le]
   dsimp [Err]
   constructor <;> nlinarith only [h1,h2,hM0]
 have hcube (a b:ℝ):(a+2*b)^3/3-2*(a+b)^3/3+a^3/3 =
     2*b^2*(a+b):=by ring
 rw [Metric.tendsto_nhds]
 intro ε hε
 let η:ℝ:=min (ε/4) (1/4)
 have hη_pos:0 < η:=lt_min (by positivity) (by norm_num)
 have hη_le_eps:η<=ε/4:=min_le_left _ _
 have hη_le_qtr:η<=1/4:=min_le_right _ _
 have hNat:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 have h_inv:Tendsto (fun N:ℕ=>(32/η^2)/(N:ℝ)) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop hNat
 have h_rpow:Tendsto (fun N:ℕ=>(32*(2:ℝ)^(3/4:ℝ)*E/η^2)/(N:ℝ)^(1/4:ℝ))
     atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 1/4)).comp hNat)
 have h_sum_lim:=h_inv.add h_rpow
 rw [add_zero] at h_sum_lim
 filter_upwards [eventually_ge_atTop (⌈4/η⌉₊+4),
   h_sum_lim.eventually_lt_const (show 0 < ε/4 by positivity)] with N hN hsmall
 have hNpos:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
 have hηN:4<=η*N:=by
   have h1:4/η<=(N:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4/η⌉₊<=N by omega))
   rw [mul_comm]
   exact (div_le_iff₀ hη_pos).mp h1
 let H:ℕ:=⌊η*N⌋₊
 have hH_le:(H:ℝ)<=η*N:=Nat.floor_le (by positivity)
 have hH_ge:η*N/2<=H:=by
   have:=Nat.lt_floor_add_one (η*N)
   linarith only [this,hηN]
 have hH_pos:0 < (H:ℝ):=by linarith only [hH_ge,hηN]
 have hH_nat_pos:1<=H:=by
   by_contra! h0
   have:H=0:=by omega
   simp [this] at hH_pos
 have h2H_lt:2*H < N:=by
   have:(2*H:ℝ) < N:=by nlinarith only [hH_le,hη_le_qtr,hNpos]
   exact_mod_cast this
 have hN2H_le:N+2*H<=2*N:=by omega
 have hErr_2N:2*Err (2*N)/((H:ℝ)^2*N) < ε/4:=by
   have hH2:(η*N/2)^2<=(H:ℝ)^2:=by nlinarith only [hH_ge,hH_pos,hηN]
   have hErr_nn:0<=Err (2*N):=by dsimp [Err];positivity
   have h1:2*Err (2*N)/((H:ℝ)^2*N) <=
       2*Err (2*N)/((η*N/2)^2*N):=by
     gcongr
   have h2:2*Err (2*N)/((η*N/2)^2*N) =
       (32/η^2)/(N:ℝ)+(32*(2:ℝ)^(3/4:ℝ)*E/η^2)/(N:ℝ)^(1/4:ℝ):=by
     dsimp [Err]
     push_cast
     rw [Real.mul_rpow (by norm_num:(0:ℝ)<=2) hNpos.le]
     have hN14:(N:ℝ)^(3/4:ℝ)*(N:ℝ)^(1/4:ℝ)=(N:ℝ):=by
       rw [<- Real.rpow_add hNpos];norm_num
     have hN14_pos:(0:ℝ) < (N:ℝ)^(1/4:ℝ):=Real.rpow_pos_of_pos hNpos _
     field_simp [hη_pos.ne',hNpos.ne',hN14_pos.ne']
     calc (2:ℝ)^5*(1+(2:ℝ)^(3/4:ℝ)*(N:ℝ)^(3/4:ℝ)*E)*(N:ℝ)^(1/4:ℝ)
         = 32*((N:ℝ)^(1/4:ℝ) +
             ((N:ℝ)^(3/4:ℝ)*(N:ℝ)^(1/4:ℝ))*(2:ℝ)^(3/4:ℝ)*E):=by ring
       _=32*((N:ℝ)^(1/4:ℝ)+(N:ℝ)*(2:ℝ)^(3/4:ℝ)*E):=by rw [hN14]
   linarith only [h1,h2,hsmall]
 have hUp:(∑ n∈Icc 1 N,f n)/N < 1+ε:=by
   have hsand:=(qit f (L0.v5 K) N H).1
   have hA:=(abs_le.mp (hT_abs (M:=N+2*H) (by omega))).2
   have hB:=(abs_le.mp (hT_abs (M:=N+H) (by omega))).1
   have hC:=(abs_le.mp (hT_abs (M:=N) (by omega))).2
   have hE1:Err N<=Err (2*N):=hErr_mono (by omega)
   have hE2:Err (N+H)<=Err (2*N):=hErr_mono (by omega)
   have hE3:Err (N+2*H)<=Err (2*N):=hErr_mono hN2H_le
   have hmain:(((N+2*H:ℕ):ℝ)^3/3-2*((N+H:ℕ):ℝ)^3/3+(N:ℝ)^3/3) =
       2*(H:ℝ)^2*((N:ℝ)+H):=by push_cast;exact hcube N H
   have hcomb:2*(H:ℝ)^2*(∑ n∈Icc 1 N,f n) <=
       2*(H:ℝ)^2*((N:ℝ)+H)+4*Err (2*N):=by
     linarith only [hsand,hA,hB,hC,hE1,hE2,hE3,hmain]
   have hden:0 < 2*(H:ℝ)^2*N:=by positivity
   have hdiv:(∑ n∈Icc 1 N,f n)/N<=((N:ℝ)+H)/N+2*Err (2*N)/((H:ℝ)^2*N):=by
     have hmul:=mul_le_mul_of_nonneg_right hcomb hNpos.le
     have hstep:(∑ n∈Icc 1 N,f n)/N <=
         (2*(H:ℝ)^2*((N:ℝ)+H)+4*Err (2*N))/(2*(H:ℝ)^2*N):=by
       rw [div_le_div_iff₀ hNpos hden]
       linarith only [hmul]
     have hsimp:(2*(H:ℝ)^2*((N:ℝ)+H)+4*Err (2*N))/(2*(H:ℝ)^2*N) =
         ((N:ℝ)+H)/N+2*Err (2*N)/((H:ℝ)^2*N):=by
       field_simp [hH_pos.ne',hNpos.ne'];ring
     linarith only [hstep,hsimp]
   have hNH:((N:ℝ)+H)/N<=1+η:=by
     rw [div_le_iff₀ hNpos];linarith only [hH_le]
   linarith only [hdiv,hNH,hErr_2N,hη_le_eps,hε]
 have hLo:1 - ε < (∑ n∈Icc 1 N,f n)/N:=by
   let N':ℕ:=N-2*H
   have hN'_add:N'+2*H=N:=by omega
   have hsand:=(qit f (L0.v5 K) N' H).2
   rw [hN'_add] at hsand
   have hA:=(abs_le.mp (hT_abs (M:=N) (by omega))).1
   have hB:=(abs_le.mp (hT_abs (M:=N'+H) (by omega))).2
   have hC:=(abs_le.mp (hT_abs (M:=N') (by omega))).1
   have hE1:Err N'<=Err (2*N):=hErr_mono (by omega)
   have hE2:Err (N'+H)<=Err (2*N):=hErr_mono (by omega)
   have hE3:Err N<=Err (2*N):=hErr_mono (by omega)
   have hmain:((N:ℝ)^3/3-2*((N'+H:ℕ):ℝ)^3/3+(N':ℝ)^3/3) =
       2*(H:ℝ)^2*((N':ℝ)+H):=by
     have hNeq:(N:ℝ)=(N':ℝ)+2*H:=by exact_mod_cast hN'_add.symm
     rw [hNeq];push_cast;exact hcube N' H
   have hcomb:2*(H:ℝ)^2*((N':ℝ)+H)-4*Err (2*N) <=
       2*(H:ℝ)^2*(∑ n∈Icc 1 N,f n):=by
     linarith only [hsand,hA,hB,hC,hE1,hE2,hE3,hmain]
   have hden:0 < 2*(H:ℝ)^2*N:=by positivity
   have hstep:(2*(H:ℝ)^2*((N':ℝ)+H)-4*Err (2*N))/(2*(H:ℝ)^2*N) <=
       (∑ n∈Icc 1 N,f n)/N:=by
     have hmul:=mul_le_mul_of_nonneg_right hcomb hNpos.le
     rw [div_le_div_iff₀ hden hNpos]
     linarith only [hmul]
   have hsimp:(2*(H:ℝ)^2*((N':ℝ)+H)-4*Err (2*N))/(2*(H:ℝ)^2*N) =
       ((N':ℝ)+H)/N-2*Err (2*N)/((H:ℝ)^2*N):=by
     field_simp [hH_pos.ne',hNpos.ne'];ring
   have hNH:1 - η<=((N':ℝ)+H)/N:=by
     rw [le_div_iff₀ hNpos]
     have hNeq:(N':ℝ)+2*H=N:=by exact_mod_cast hN'_add
     linarith only [hNeq,hH_le]
   linarith only [hstep,hsimp,hNH,hErr_2N,hη_le_eps,hε]
 rw [Real.dist_eq,abs_lt]
 constructor <;> linarith only [hUp,hLo]
end OMA.A0
end
