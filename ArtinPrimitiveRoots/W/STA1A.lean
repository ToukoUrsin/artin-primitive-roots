/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Completely split primes in a Galois number field and the coefficients `L0.qh` of -ζ_K'/ζ_K.

Three lemmas of this file are derived from the file
`proofs/ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i.lean` of
lefttosolve2/open-math-agents (https://github.com/lefttosolve2/open-math-agents), commit
f9b050eddd58ec2f77247bd1d093f3dc21da250b (29 November 2026, GitHub account parker-spec),
Apache License 2.0, Copyright 2026 Guillaume Baud and the Left to Solve contributors:
`STA1_qhc` is `L0.qhc`, `STA1_nonprime` is `nonprime_vonMangoldt_sum_tendsto_zero`, and `STA1_main`
follows `qhh`. Changes, made on 29 November 2026: ported to Lean 4.36.0 and Mathlib fc4f59e5 and
restated for the definitions of this project. See also the NOTICE file.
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
-/
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.Port.L0

open Filter Finset NumberField Ideal Real
open scoped Topology

noncomputable section
namespace Artin
open scoped Classical

lemma STA1_qhc (K:Type*) [Field K] [NumberField K] (p:ℕ) (hp:p.Prime) (S:Prop) (hS:∀ P:(Ideal.span {(p:ℤ)}).primesOver (𝓞 K),S<->absNorm P.val=p) (hu:∀ P:(Ideal.span {(p:ℤ)}).primesOver (𝓞 K),P.val.ramificationIdx ℤ=1):L0.qh K p=if S then (Module.finrank ℚ K:ℝ)*Real.log p else 0:=by
 have:Fact p.Prime:=⟨hp⟩
 let B:=(Ideal.span {(p:ℤ)}).primesOver (𝓞 K)
 let T:={u:L0.q8 K × ℕ // L0.vd K u=p}
 have hN (u:T):absNorm u.val.1.val=p/\u.val.2+1=1:=hp.pow_eq_iff.mp u.property
 let inc (u:T):B :=
   ⟨u.val.1.val,u.val.1.property.1,by
     have h:=L0.qel K u.val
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
   rw [if_pos hs,L0.qh]
   change (∑' u:T,Real.log (absNorm u.val.1.val))=_
   simp only [(hN _).1,tsum_const,nsmul_eq_mul,Nat.card_congr e,hcard]
 . have:IsEmpty T:=⟨fun u=>hs ((hS (inc u)).mpr (hN u).1)⟩
   rw [if_neg hs]
   all_goals exact tsum_empty (f:=fun u:T=>Real.log (absNorm u.val.1.val))

/-- Fundamental identity for a Galois field, and constancy of `e`, `f` over `p`. -/
lemma STA1_gal (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (p : ℕ) (hp : p.Prime) :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard *
      ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) * (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K))
      = Module.finrank ℚ K ∧
    ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.val.ramificationIdx ℤ = (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) ∧
      P.val.inertiaDeg ℤ = (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) := by
  haveI hpi : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  refine ⟨?_, ?_⟩
  · rw [ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (Ideal.span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ),
      IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K]
  · rintro ⟨P, hP1, hP2⟩
    exact ⟨(ramificationIdxIn_eq_ramificationIdx _ P Gal(K/ℚ)).symm,
      (inertiaDegIn_eq_inertiaDeg _ P Gal(K/ℚ)).symm⟩

/-- A completely split prime is unramified. -/
lemma STA1_split_unram (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (p : ℕ) (hp : p.Prime)
    (hs : SplitsCompletely K p) :
    ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.val.ramificationIdx ℤ = 1 := by
  obtain ⟨hcard, hP⟩ := STA1_gal K p hp
  intro P
  rw [(hP P).1]
  unfold SplitsCompletely at hs
  rw [hs] at hcard
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h1 := Nat.eq_of_mul_eq_mul_left hn (hcard.trans (mul_one _).symm)
  exact Nat.eq_one_of_mul_eq_one_right h1

/-- At an unramified prime of a Galois field, `qh K p = [K:ℚ] log p` if `p` splits completely, else `0`. -/
lemma STA1_qh_unram (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (p : ℕ) (hp : p.Prime)
    (hu : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.val.ramificationIdx ℤ = 1) :
    L0.qh K p = if SplitsCompletely K p then (Module.finrank ℚ K : ℝ) * Real.log p else 0 := by
  obtain ⟨hcard, hP⟩ := STA1_gal K p hp
  refine STA1_qhc K p hp (SplitsCompletely K p) ?_ hu
  rintro ⟨P, hP1, hP2⟩
  have he := (hP ⟨P, hP1, hP2⟩).1
  have hf := (hP ⟨P, hP1, hP2⟩).2
  rw [hu ⟨P, hP1, hP2⟩] at he
  rw [← he, one_mul] at hcard
  have hnorm : p ^ P.inertiaDeg ℤ = absNorm P := Ideal.pow_inertiaDeg p P
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  unfold SplitsCompletely
  change _ ↔ absNorm P = p
  rw [← hnorm]
  constructor
  · intro hs
    rw [hs] at hcard
    have h1 : (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) = 1 :=
      Nat.eq_of_mul_eq_mul_left hn (hcard.trans (mul_one _).symm)
    rw [hf, h1, pow_one]
  · intro h
    have hf' : P.inertiaDeg ℤ = 1 :=
      Nat.pow_right_injective hp.two_le (show p ^ P.inertiaDeg ℤ = p ^ 1 by rw [pow_one]; exact h)
    rw [hf] at hf'
    rw [hf', mul_one] at hcard
    exact hcard

/-- Primes not dividing the discriminant are unramified. -/
lemma STA1_discr_unram (K : Type*) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (hd : p ∉ (NumberField.discr K).natAbs.primeFactors) :
    ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.val.ramificationIdx ℤ = 1 := by
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnd : ¬ (p : ℤ) ∣ NumberField.discr K := by
    intro h
    apply hd
    rw [Nat.mem_primeFactors]
    exact ⟨hp, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)⟩
  have H := (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hpZ).mp hnd
  rintro ⟨P, hP1, hP2⟩
  have hmem : ((p : ℤ) : 𝓞 K) ∈ P := by
    have h0 : (p : ℤ) ∈ P.under ℤ := by
      rw [← hP2.over]
      exact Ideal.mem_span_singleton_self _
    have h1 := Ideal.mem_comap.mp h0
    simpa using h1
  exact (Ideal.ramificationIdx_eq_one_iff).mpr (H P hP1 hmem)

lemma STA1_nonprime:Tendsto (fun N:ℕ => (∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),ArithmeticFunction.vonMangoldt n)/N) atTop (𝓝 0):=by
 have hNat:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 have hlog_sq:Tendsto (fun N:ℕ=>(Real.log N)^2/(N:ℝ)^(1/2:ℝ)) atTop (𝓝 0):=by
   have h1:=(isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp hNat
   have h2:=h1.mul h1
   rw [mul_zero] at h2
   refine h2.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with N hN
   have hNpos:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
   change (Real.log N/(N:ℝ)^(1/4:ℝ))*(Real.log N/(N:ℝ)^(1/4:ℝ))=_
   rw [div_mul_div_comm,<- sq,<- Real.rpow_add hNpos];norm_num
 have htop:Tendsto (fun N:ℕ=>(1/Real.log 2)*((Real.log N)^2/(N:ℝ)^(1/2:ℝ)))
     atTop (𝓝 0):=by
   simpa using hlog_sq.const_mul (1/Real.log 2)
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
   (.of_forall fun N=>div_nonneg (sum_nonneg fun n _=>ArithmeticFunction.vonMangoldt_nonneg)
     (Nat.cast_nonneg _)) ?_
 filter_upwards [eventually_ge_atTop 2] with N hN
 have hNpos:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
 have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
 let B:=(Icc 1 N).filter (fun n=>IsPrimePow n/\¬ n.Prime)
 have hsum_eq:∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),ArithmeticFunction.vonMangoldt n =
     ∑ n∈B,ArithmeticFunction.vonMangoldt n:=by
   symm
   refine sum_subset (fun n hn=>?_) fun n hn hnb=>?_
   . simp only [B,mem_filter] at hn ⊢;exact ⟨hn.1,hn.2.2⟩
   . simp only [B,mem_filter] at hn hnb
     have hnot:¬ IsPrimePow n:=fun hpp=>hnb ⟨hn.1,hpp,hn.2⟩
     exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot
 rw [hsum_eq]
 have hterm (n:ℕ) (hn:n∈B):ArithmeticFunction.vonMangoldt n<=Real.log N:=by
   have hn1:=mem_Icc.mp (mem_filter.mp hn).1
   have hmin_pos:(0:ℝ) < n.minFac:=by exact_mod_cast Nat.minFac_pos n
   have hmin_le:(n.minFac:ℝ)<=N:=by
     exact_mod_cast (Nat.minFac_le (by omega:0 < n)).trans hn1.2
   rw [ArithmeticFunction.vonMangoldt_apply]
   split_ifs
   . exact Real.log_le_log hmin_pos hmin_le
   . exact Real.log_nonneg (by exact_mod_cast (show 1<=N by omega))
 have hcard:B.card<=Nat.sqrt N*Nat.log 2 N:=by
   let T:=(Icc 1 (Nat.sqrt N)) ×ˢ (Icc 1 (Nat.log 2 N))
   have hTcard:T.card=Nat.sqrt N*Nat.log 2 N:=by simp [T]
   rw [<- hTcard]
   refine card_le_card_of_injOn (fun n=>(n.minFac,n.factorization n.minFac)) ?_ ?_
   . intro n hn
     obtain ⟨hnI,hpp,hnp⟩:=mem_filter.mp hn
     obtain ⟨p,m,hp,hm,rfl⟩:=(isPrimePow_nat_iff n).mp hpp
     have hm2:2<=m:=by
       by_contra! hlt
       have:m=1:=by omega
       subst this;simp [hp] at hnp
     have hmf:(p^m).minFac=p:=hp.pow_minFac (by omega)
     have hfac:(p^m).factorization p=m:=by simp [hp.factorization_pow]
     simp only [T,Finset.mem_coe,mem_product,mem_Icc,hmf,hfac]
     have hpmN:p^m<=N:=(mem_Icc.mp hnI).2
     have hp2:p^2<=N:=(Nat.pow_le_pow_right hp.pos hm2).trans hpmN
     have h2m:2^m<=N:=(Nat.pow_le_pow_left hp.two_le m).trans hpmN
     exact ⟨⟨hp.pos,Nat.le_sqrt.mpr (by simpa [sq] using hp2)⟩,
       ⟨by omega,Nat.le_log_of_pow_le (by decide) h2m⟩⟩
   . intro n₁ hn₁ n₂ hn₂ heq
     obtain ⟨p₁,m₁,hp₁,hm₁,rfl⟩:=(isPrimePow_nat_iff n₁).mp (mem_filter.mp hn₁).2.1
     obtain ⟨p₂,m₂,hp₂,hm₂,rfl⟩:=(isPrimePow_nat_iff n₂).mp (mem_filter.mp hn₂).2.1
     have h1:(p₁^m₁).minFac=p₁:=hp₁.pow_minFac (by omega)
     have h2:(p₂^m₂).minFac=p₂:=hp₂.pow_minFac (by omega)
     have hf1:(p₁^m₁).factorization p₁=m₁:=by simp [hp₁.factorization_pow]
     have hf2:(p₂^m₂).factorization p₂=m₂:=by simp [hp₂.factorization_pow]
     simp only [h1,h2,hf1,hf2,Prod.mk.injEq] at heq
     rw [heq.1,heq.2]
 have hsqrt:(Nat.sqrt N:ℝ)<=(N:ℝ)^(1/2:ℝ):=by
   rw [<- Real.sqrt_eq_rpow]
   exact Real.le_sqrt_of_sq_le (by exact_mod_cast (show Nat.sqrt N^2<=N by rw [sq];exact Nat.sqrt_le N))
 have hlog2N:(Nat.log 2 N:ℝ)<=Real.log N/Real.log 2:=by
   rw [le_div_iff₀ hlog2]
   have hpow:((2:ℝ)^(Nat.log 2 N))<=N:=by
     exact_mod_cast Nat.pow_log_le_self 2 (by omega:N≠0)
   have h:=Real.log_le_log (by positivity) hpow
   rwa [Real.log_pow] at h
 have hsum_le:∑ n∈B,ArithmeticFunction.vonMangoldt n<=(B.card:ℝ)*Real.log N:=by
   calc ∑ n∈B,ArithmeticFunction.vonMangoldt n
       <= ∑ _n∈B,Real.log N:=sum_le_sum hterm
     _=(B.card:ℝ)*Real.log N:=by simp
 have hB_le:(B.card:ℝ)<=(N:ℝ)^(1/2:ℝ)*(Real.log N/Real.log 2):=by
   calc (B.card:ℝ)<=(Nat.sqrt N:ℝ)*(Nat.log 2 N:ℝ):=by exact_mod_cast hcard
     _<=(N:ℝ)^(1/2:ℝ)*(Real.log N/Real.log 2) :=
         mul_le_mul hsqrt hlog2N (Nat.cast_nonneg _) (by positivity)
 have hlogN_nn:0<=Real.log N:=Real.log_nonneg (by exact_mod_cast (show 1<=N by omega))
 calc (∑ n∈B,ArithmeticFunction.vonMangoldt n)/N
     <= ((N:ℝ)^(1/2:ℝ)*(Real.log N/Real.log 2)*Real.log N)/N:=by
       gcongr;exact hsum_le.trans (mul_le_mul_of_nonneg_right hB_le hlogN_nn)
   _=(1/Real.log 2)*((Real.log N)^2/(N:ℝ)^(1/2:ℝ)):=by
       have hsq:(N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ)=(N:ℝ):=by
         rw [<- Real.rpow_add hNpos];norm_num
       have hNh:(0:ℝ) < (N:ℝ)^(1/2:ℝ):=Real.rpow_pos_of_pos hNpos _
       field_simp [hNpos.ne',hlog2.ne',hNh.ne']
       nlinarith [hsq]

lemma STA1_qhN_le (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    L0.qh K N ≤ (Module.finrank ℚ K : ℝ) * Real.log N :=
  (L0.qdl K N).trans (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log (Nat.cast_nonneg _))

/-- The bound: `0 ≤ ∑_{n ≤ N} qh K n - [K:ℚ] θ_split(N) ≤ [K:ℚ] ∑_{n ≤ N, n not prime} Λ(n) + [K:ℚ] log N + C`. -/
lemma STA1_key (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (N : ℕ) :
    0 ≤ (∑ n ∈ Icc 1 N, L0.qh K n) - (Module.finrank ℚ K : ℝ) * splitTheta K N ∧
    (∑ n ∈ Icc 1 N, L0.qh K n) - (Module.finrank ℚ K : ℝ) * splitTheta K N ≤
      (Module.finrank ℚ K : ℝ) *
        (∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n)
      + (Module.finrank ℚ K : ℝ) * Real.log N
      + ∑ n ∈ (NumberField.discr K).natAbs.primeFactors, L0.qh K n := by
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd_def
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set R := (NumberField.discr K).natAbs.primeFactors with hR
  set T := {p ∈ N.primesBelow | SplitsCompletely K p} with hT
  have hTsub : T ⊆ Icc 1 N := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp'' := Nat.mem_primesBelow.mp hp'.1
    rw [Finset.mem_Icc]
    exact ⟨hp''.2.one_lt.le, hp''.1.le⟩
  have hθ : d * splitTheta K N = ∑ p ∈ T, L0.qh K p := by
    rw [show splitTheta K N = ∑ p ∈ T, Real.log p from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_filter.mp hp
    have hpr := (Nat.mem_primesBelow.mp hp'.1).2
    rw [STA1_qh_unram K p hpr (STA1_split_unram K p hpr hp'.2), if_pos hp'.2]
  have hsplit : ∑ n ∈ Icc 1 N, L0.qh K n =
      ∑ n ∈ Icc 1 N \ T, L0.qh K n + ∑ p ∈ T, L0.qh K p := (Finset.sum_sdiff hTsub).symm
  rw [hsplit, hθ, add_sub_cancel_right]
  refine ⟨Finset.sum_nonneg fun n _ => L0.v5 K n, ?_⟩
  have hlogN : 0 ≤ d * Real.log N := mul_nonneg hd0 (Real.log_natCast_nonneg N)
  have hpt : ∀ n ∈ Icc 1 N \ T, L0.qh K n ≤
      ((if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0) +
        (if n = N then d * Real.log N else 0)) + (if n ∈ R then L0.qh K n else 0) := by
    intro n hn
    have hn' := Finset.mem_sdiff.mp hn
    have hnI := Finset.mem_Icc.mp hn'.1
    have g1 : 0 ≤ (if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0) := by
      split_ifs <;> first | exact le_rfl | exact mul_nonneg hd0 ArithmeticFunction.vonMangoldt_nonneg
    have g2 : 0 ≤ (if n = N then d * Real.log N else 0) := by
      split_ifs
      · exact hlogN
      · exact le_rfl
    have g3 : 0 ≤ (if n ∈ R then L0.qh K n else 0) := by
      split_ifs
      · exact L0.v5 K n
      · exact le_rfl
    by_cases hpr : n.Prime
    · by_cases hnN : n = N
      · have h : L0.qh K n ≤ d * Real.log N := by
          rw [← hnN]
          exact STA1_qhN_le K n
        rw [if_pos hnN]
        linarith
      · have hlt : n < N := lt_of_le_of_ne hnI.2 hnN
        have hns : ¬ SplitsCompletely K n := by
          intro hs
          apply hn'.2
          exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hlt, hpr⟩, hs⟩
        by_cases hnR : n ∈ R
        · rw [if_pos hnR]
          linarith
        · have h0 := STA1_qh_unram K n hpr (STA1_discr_unram K n hpr hnR)
          rw [if_neg hns] at h0
          rw [if_neg hnR]
          linarith
    · have h := L0.qdl K n
      rw [if_pos hpr]
      linarith
  calc ∑ n ∈ Icc 1 N \ T, L0.qh K n
      ≤ ∑ n ∈ Icc 1 N \ T, (((if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0) +
        (if n = N then d * Real.log N else 0)) + (if n ∈ R then L0.qh K n else 0)) :=
        Finset.sum_le_sum hpt
    _ = (∑ n ∈ Icc 1 N \ T, (if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0)) +
        (∑ n ∈ Icc 1 N \ T, (if n = N then d * Real.log N else 0)) +
        (∑ n ∈ Icc 1 N \ T, (if n ∈ R then L0.qh K n else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ d * (∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n)
        + d * Real.log N + ∑ n ∈ R, L0.qh K n := by
        gcongr ?_ + ?_ + ?_
        · calc (∑ n ∈ Icc 1 N \ T, (if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0))
              ≤ ∑ n ∈ Icc 1 N, (if ¬ n.Prime then d * ArithmeticFunction.vonMangoldt n else 0) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun n _ _ => ?_
                split_ifs <;> first | exact le_rfl | exact mul_nonneg hd0 ArithmeticFunction.vonMangoldt_nonneg
            _ = d * (∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n) := by
                rw [Finset.sum_filter, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => ?_
                split_ifs <;> simp
        · rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact hlogN
        · rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2)
            fun n _ _ => L0.v5 K n

/-- [K:ℚ] θ_split(N)/N → 1 from the prime ideal theorem in the form ∑_{n ≤ N} qh K n / N → 1. -/
theorem STA1_main (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, L0.qh K n) / N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (Module.finrank ℚ K : ℝ) * splitTheta K N / (N : ℝ)) atTop (𝓝 1) := by
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd_def
  set C : ℝ := ∑ n ∈ (NumberField.discr K).natAbs.primeFactors, L0.qh K n with hC_def
  have hlog : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, Real.rpow_one] using h1
  have hC : Tendsto (fun N : ℕ => C / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hU : Tendsto (fun N : ℕ => (d * (∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n) + d * Real.log N + C) / N) atTop (𝓝 0) := by
    have h2 := ((STA1_nonprime.const_mul d).add (hlog.const_mul d)).add hC
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun N => ?_
    ring
  have hE : Tendsto (fun N : ℕ => ((∑ n ∈ Icc 1 N, L0.qh K n) - d * splitTheta K N) / N)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun N => ?_) (fun N => ?_)
    · exact div_nonneg (STA1_key K N).1 (Nat.cast_nonneg _)
    · exact div_le_div_of_nonneg_right (STA1_key K N).2 (Nat.cast_nonneg _)
  have h3 := h.sub hE
  rw [sub_zero] at h3
  refine h3.congr fun N => ?_
  ring

end Artin
