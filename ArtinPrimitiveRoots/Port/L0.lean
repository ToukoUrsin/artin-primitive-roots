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

Part used: namespaces `L0`, `C0`, `D0` (ideal counting; the Dirichlet series of the logarithmic
derivative of ζ_K).
Changes, made on 29 and 30 November 2026: ported to Lean 4.36.0 and Mathlib fc4f59e5, and split into
the files of this directory; proofs were repaired where the port required it.
Changes Copyright 2026 Touko Ursin. This file is released under the Apache
License, Version 2.0; see the LICENSE and NOTICE files.
-/
import ArtinPrimitiveRoots.Port.Base

-- the ported proofs were written for a larger default budget
set_option maxHeartbeats 1600000

noncomputable section
namespace L0
open Polynomial Filter
open scoped Topology Classical
section AnalyticContinuation
open Asymptotics MeasureTheory Complex
lemma qk2 {a:ℝ} (ha₀:0<=a) (ha₁:a < 1) {z:ℂ} (hz:‖z‖=1):0<=3*(-log (1-a)).re+4*(-log (1-a*z)).re+(-log (1-a*z^2)).re:=by
 have hac₀:‖(a:ℂ)‖ < 1:=by
   simpa only [Complex.norm_of_nonneg ha₀] using ha₁
 have hac₁:‖a*z‖ < 1:=by rwa [norm_mul,hz,mul_one]
 have hac₂:‖a*z^2‖ < 1:=by rwa [norm_mul,norm_pow,hz,one_pow,mul_one]
 rw [<- ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
   ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
   (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
 refine tsum_nonneg fun n=>?_
 simp only [<- ofReal_pow,div_natCast_re,ofReal_re,mul_pow,mul_re,ofReal_im,zero_mul,
   sub_zero]
 rcases n.eq_zero_or_pos with rfl | hn
 . simp
 . simp only [<- mul_div_assoc,<- add_div]
   refine div_nonneg ?_ n.cast_nonneg
   rw [<- pow_mul,pow_mul',sq,mul_re,<- sq,<- sq,<- sq_norm_sub_sq_re,norm_pow,hz]
   convert! (show 0<=2*a^n*((z^n).re+1)^2 by positivity) using 1
   ring
lemma qkd {ι:Type*} (a:ι->ℝ) (z:ι->ℂ) (ha:∀ i,0<=a i) (ha':∀ i,a i < 1) (hz:∀ i,‖z i‖=1) (hs₀:Summable (fun i=>-log (1-(a i:ℂ)))) (hs₁:Summable (fun i=>-log (1-(a i:ℂ)*z i))) (hs₂:Summable (fun i=>-log (1-(a i:ℂ)*z i^2))):1<=‖exp (∑' i,-log (1-(a i:ℂ)))^3 * exp (∑' i,-log (1-(a i:ℂ)*z i))^4 * exp (∑' i,-log (1-(a i:ℂ)*z i^2))‖:=by
 have h₀:=(hasSum_re hs₀.hasSum).summable.mul_left 3
 have h₁:=(hasSum_re hs₁.hasSum).summable.mul_left 4
 have h₂:=(hasSum_re hs₂.hasSum).summable
 simp only [<- exp_nat_mul,Nat.cast_ofNat,<- exp_add,norm_exp,add_re,mul_re,
  re_ofNat,im_ofNat,zero_mul,sub_zero,Real.one_le_exp_iff]
 rw [re_tsum hs₀,re_tsum hs₁,re_tsum hs₂,<- tsum_mul_left,<- tsum_mul_left,
  <- h₀.tsum_add h₁,<- (h₀.add h₁).tsum_add h₂]
 exact tsum_nonneg fun i=>qk2 (ha i) (ha' i) (hz i)
lemma qmc (Z:ℂ->ℂ) (t:ℝ) (hpole:(fun x:ℝ=>Z (1+x)) =O[𝓝[>] 0] fun x=>(1:ℂ)/x) (hd:DifferentiableAt ℂ Z (1+I*t)) (hc:ContinuousAt Z (1+2*I*t)) (hprod:∀ x:ℝ,0 < x → 1<=‖Z (1+x)^3*Z (1+x+I*t)^4*Z (1+x+2*I*t)‖):Z (1+I*t)≠0:=by
 intro hz
 have hzero:(fun x:ℝ=>Z (1+x+I*t)) =O[𝓝[>] 0] fun x=>(x:ℂ):=by
   simp_rw [add_comm (1:ℂ),add_assoc]
   have h:=hd.hasDerivAt
   rw [<- zero_add (1+_)] at h
   simpa only [zero_add,hz,sub_zero] using
     (Complex.isBigO_comp_ofReal_nhds
       (h.comp_add_const 0 _).differentiableAt.isBigO_sub).mono nhdsWithin_le_nhds
 have hreg:(fun x:ℝ=>Z (1+x+2*I*t)) =O[𝓝[>] 0] fun _=>(1:ℂ):=by
   apply IsBigO.mono _ nhdsWithin_le_nhds
   simp_rw [add_comm (1:ℂ),add_assoc]
   rw [<- zero_add (1+_)] at hc
   exact (hc.comp (f:=fun x:ℝ=>x+(1+2*I*t)) (x:=0) (by fun_prop)).tendsto.isBigO_one ℂ
 have hcancel (x:ℝ):((1/x)^3*x^4*1:ℂ)=x:=by
   rcases eq_or_ne x 0 with rfl | hx
   . norm_num
   . have hx':(x:ℂ)≠0:=ofReal_ne_zero.mpr hx
     field_simp
 have hlo:(fun _:ℝ=>(1:ℝ)) =O[𝓝[>] 0]
     fun x:ℝ=>Z (1+x)^3*Z (1+x+I*t)^4*Z (1+x+2*I*t) :=
   IsBigO.of_bound' (eventually_nhdsWithin_of_forall fun x hx =>
     (norm_one (α:=ℝ)).symm ▸ hprod x hx)
 have h:=((hpole.pow 3).mul (hzero.pow 4)).mul hreg
 simp only [hcancel] at h
 have hh:=(hlo.trans h).norm_right
 simp only [norm_real] at hh
 exact isLittleO_irrefl (.of_forall fun _=>one_ne_zero)
   (hh.of_norm_right.trans_isLittleO (isLittleO_id_one.mono nhdsWithin_le_nhds))
end AnalyticContinuation
end L0
noncomputable section
open NumberField
open scoped Topology nonZeroDivisors
namespace C0
section E0
variable (L:Type*) [Field L] [NumberField L]
abbrev qv:Type _:={I:Ideal (𝓞 L) // I≠⊥}
noncomputable def q2 (n:ℕ):ℕ :=
 Nat.card {I:qv L // Ideal.absNorm I.1=n}
lemma qeu:q2 L 0=0:=by
 unfold q2
 rw [Nat.card_eq_zero]
 exact Or.inl ⟨fun ⟨⟨I,hI⟩,hnorm⟩=>hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩
lemma qdg {s:ℂ} (hs:1 < s.re):NumberField.dedekindZeta L s = ∑' n:ℕ,(q2 L n:ℂ)*(n:ℂ)^(-s):=by
 unfold NumberField.dedekindZeta LSeries
 refine tsum_congr fun n=>?_
 unfold LSeries.term
 rcases Nat.eq_zero_or_pos n with rfl | hn
 . have hs0:s≠0:=by rintro rfl;norm_num at hs
   simp [qeu,Complex.zero_cpow (neg_ne_zero.mpr hs0)]
 . simp only [hn.ne',↓reduceIte]
   rw [Complex.cpow_neg,div_eq_mul_inv]
   congr 1
   unfold q2
   have hequiv:{I:Ideal (𝓞 L) // Ideal.absNorm I=n} ≃
       {I:qv L // Ideal.absNorm I.1=n}:=by
     refine {
       toFun:=fun ⟨I,hI⟩=>⟨⟨I,?_⟩,hI⟩
       invFun:=fun ⟨⟨I,_⟩,hI⟩=>⟨I,hI⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
     intro h
     rw [h,Ideal.absNorm_bot] at hI
     lia
   exact_mod_cast Nat.card_congr hequiv
lemma qgz:(fun n:ℕ=>∑ k∈Finset.Icc 1 n,(q2 L k:ℝ)) =O[Filter.atTop] (fun n:ℕ=>(n:ℝ)^(1:ℝ)):=by
 classical
 have h_finite:∀ (b:ℕ),{I:qv L | Ideal.absNorm I.1=b}.Finite:=fun b =>
   Set.Finite.preimage (f:=fun I:qv L=>I.1) (fun _ _ _ _=>Subtype.ext)
     (Ideal.finite_setOfPred_absNorm_eq (S:=𝓞 L) b)
 have h_sum_card:∀ n:ℕ,∑ k∈Finset.Icc 1 n,q2 L k =
     Nat.card {I:qv L // Ideal.absNorm I.1<=n}:=fun n=>by
   have key:=Finset.card_preimage_eq_sum_card_image_eq (f:=fun I:qv L =>
     Ideal.absNorm I.1) (s:=Finset.Icc 1 n) (fun b _=>h_finite b)
   rw [show ((fun I:qv L=>Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
       {I:qv L | Ideal.absNorm I.1<=n} by
     ext ⟨I,hI⟩
     simp only [Set.mem_preimage,Finset.coe_Icc,Set.mem_Icc,Set.mem_ofPred_eq]
     exact ⟨fun h=>h.2,fun h =>
       ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI),h⟩⟩] at key
   exact key.symm
 have h_card_bridge:∀ n:ℕ,
     Nat.card {I:qv L // Ideal.absNorm I.1<=n} =
     Nat.card {I:(Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1:ℕ):ℝ)<=(n:ℝ)} :=
   fun n=>Nat.card_congr
     { toFun:=fun ⟨⟨I,hI⟩,hn⟩ =>
         ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hI⟩,by exact_mod_cast hn⟩
       invFun:=fun ⟨⟨I,hI⟩,hn⟩ =>
         ⟨⟨I,mem_nonZeroDivisors_iff_ne_zero.mp hI⟩,by exact_mod_cast hn⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
 refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
   (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
     tendsto_natCast_atTop_atTop).congr' ?_)
 filter_upwards with n
 simp only [Function.comp_apply,Real.rpow_one]
 rw [<- Nat.cast_sum,h_sum_card n,h_card_bridge n]
 push_cast
 rfl
lemma qc5 {s:ℂ} (hs:1 < s.re):Summable fun n:ℕ=>‖(q2 L n:ℂ)*(n:ℂ)^(-s)‖:=by
 classical
 have h_lss:LSeriesSummable (fun n:ℕ=>((q2 L n:ℝ):ℂ)) s :=
   LSeriesSummable_of_sum_norm_bigO_and_nonneg
     (f:=fun n=>(q2 L n:ℝ))
     (qgz L) (fun _=>Nat.cast_nonneg _) zero_le_one
     (by exact_mod_cast hs)
 have h_term_eq:LSeries.term (fun n:ℕ=>((q2 L n:ℝ):ℂ)) s =
     fun n=>(q2 L n:ℂ)*(n:ℂ)^(-s):=by
   funext n
   simp only [LSeries.term]
   split_ifs with hn
   . subst hn
     simp [qeu]
   . simp [Complex.cpow_neg,div_eq_mul_inv]
 exact (h_term_eq ▸ h_lss :
   Summable fun n=>(q2 L n:ℂ)*(n:ℂ)^(-s)).norm
noncomputable def qbo {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι) (ha:a ∉ s):({i // i∈insert a s}->ℕ) ≃ ℕ × ({i // i∈s}->ℕ):=
 ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd
@[simp] private lemma insertPiEquiv_fst {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι)
 (ha:a ∉ s) (e:{i // i∈insert a s}->ℕ) :
 (qbo a s ha e).1=e ⟨a,Finset.mem_insert_self a s⟩:=rfl
@[simp] private lemma insertPiEquiv_snd {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι)
 (ha:a ∉ s) (e:{i // i∈insert a s}->ℕ) (i:{i // i∈s}) :
 (qbo a s ha e).2 i=e ⟨i.1,Finset.mem_insert_of_mem i.2⟩:=rfl
lemma qk9 {ι:Type*} [DecidableEq ι] (g:ι->ℂ) (a:ι) (s:Finset ι) (ha:a ∉ s) (e:{i // i∈insert a s}->ℕ):∏ i∈(insert a s).attach,g i.1^e i = g a^(qbo a s ha e).1 * ∏ i∈s.attach,g i.1^(qbo a s ha e).2 i:=by
 rw [insertPiEquiv_fst]
 conv_rhs=>rw [show (∏ i∈s.attach,g i.1^(qbo a s ha e).2 i)
   = ∏ i∈s.attach,g i.1^e ⟨i.1,Finset.mem_insert_of_mem i.2⟩ from
   Finset.prod_congr rfl fun i _=>by rw [insertPiEquiv_snd]]
 rw [Finset.attach_insert,Finset.prod_insert,Finset.prod_image]
 . exact fun x _ y _ h=>Subtype.ext (Subtype.mk.inj h)
 . simpa only [Finset.mem_image,Finset.mem_attach,Subtype.mk.injEq,true_and,
     Subtype.exists,exists_prop,exists_eq_right] using ha
lemma qed {ι:Type*} (g:ι->ℂ) (hg:∀ i,‖g i‖ < 1) (s:Finset ι):(Summable fun e:{i // i∈s}->ℕ=>‖∏ i∈s.attach,g i.1^e i‖) /\ HasSum (fun e:{i // i∈s}->ℕ=>∏ i∈s.attach,g i.1^e i) (∏ i∈s,(1-g i)⁻¹):=by
 classical
 induction s using Finset.induction with
 | empty =>
   rw [Finset.prod_empty]
   refine ⟨?_,?_⟩
   . have h1:(fun e:{i // i∈(∅:Finset ι)}->ℕ=>‖∏ i∈Finset.attach ∅,g i.1^e i‖)
         = fun _=>(1:ℝ):=by
       funext e
       simp [Finset.attach_empty]
     rw [h1]
     exact (hasSum_unique (fun _:{i // i∈(∅:Finset ι)}->ℕ=>(1:ℝ))).summable
   . have h1:(fun e:{i // i∈(∅:Finset ι)}->ℕ=>∏ i∈Finset.attach ∅,g i.1^e i)
         = fun _=>(1:ℂ):=by
       funext e
       simp [Finset.attach_empty]
     rw [h1]
     exact hasSum_unique (fun _:{i // i∈(∅:Finset ι)}->ℕ=>(1:ℂ))
 | insert a s ha ih =>
   obtain ⟨ihsum,ihhas⟩:=ih
   rw [Finset.prod_insert ha]
   have hgeo:HasSum (fun n:ℕ=>g a^n) (1-g a)⁻¹ :=
     hasSum_geometric_of_norm_lt_one (hg a)
   have hgeosum:Summable (fun n:ℕ=>‖g a^n‖):=by
     simp_rw [norm_pow]
     exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
   have hprodsum:Summable (fun x:ℕ × ({i // i∈s}->ℕ) =>
       g a^x.1*∏ i∈s.attach,g i.1^x.2 i) :=
     summable_mul_of_summable_norm (f:=fun n:ℕ=>g a^n)
       (g:=fun e:{i // i∈s}->ℕ=>∏ i∈s.attach,g i.1^e i) hgeosum ihsum
   have hHsum:Summable (fun x:ℕ × ({i // i∈s}->ℕ) =>
       ‖g a^x.1*∏ i∈s.attach,g i.1^x.2 i‖) :=
     Summable.mul_norm (f:=fun n:ℕ=>g a^n)
       (g:=fun e:{i // i∈s}->ℕ=>∏ i∈s.attach,g i.1^e i) hgeosum ihsum
   have hHhas:HasSum (fun x:ℕ × ({i // i∈s}->ℕ) =>
       g a^x.1*∏ i∈s.attach,g i.1^x.2 i) ((1-g a)⁻¹*∏ i∈s,(1-g i)⁻¹) :=
     HasSum.mul (f:=fun n:ℕ=>g a^n)
       (g:=fun e:{i // i∈s}->ℕ=>∏ i∈s.attach,g i.1^e i) hgeo ihhas hprodsum
   refine ⟨?_,?_⟩
   . have heq:(fun e:{i // i∈insert a s}->ℕ=>‖∏ i∈(insert a s).attach,g i.1^e i‖)
         = (fun x:ℕ × ({i // i∈s}->ℕ) =>
             ‖g a^x.1*∏ i∈s.attach,g i.1^x.2 i‖) ∘ qbo a s ha:=by
       funext e
       rw [Function.comp_apply,qk9 g a s ha e]
     rw [heq]
     exact (qbo a s ha).summable_iff.mpr hHsum
   . have heq:(fun e:{i // i∈insert a s}->ℕ=>∏ i∈(insert a s).attach,g i.1^e i)
         = (fun x:ℕ × ({i // i∈s}->ℕ) =>
             g a^x.1*∏ i∈s.attach,g i.1^x.2 i) ∘ qbo a s ha:=by
       funext e
       rw [Function.comp_apply,qk9 g a s ha e]
     rw [heq]
     exact (qbo a s ha).hasSum_iff.mpr hHhas
lemma qn9 {ι:Type*} (S:Finset ι) (m:ι->ℕ) (z:ℂ):(∏ i∈S,(m i:ℂ)^z)=((∏ i∈S,m i:ℕ):ℂ)^z:=by
 classical
 induction S using Finset.induction with
 | empty=>simp
 | insert a s ha ih =>
   rw [Finset.prod_insert ha,Finset.prod_insert ha,ih,Nat.cast_mul,
     Complex.natCast_mul_natCast_cpow]
lemma qbj {s:ℂ} (hs:1 < s.re) (p_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}):‖(Ideal.absNorm p_.1:ℂ)^(-s)‖ < 1:=by
 have hne0:Ideal.absNorm p_.1≠0:=fun h=>p_.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
 have hne1:Ideal.absNorm p_.1≠1:=fun h=>p_.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
 have h2:2<=Ideal.absNorm p_.1:=by lia
 rw [Complex.norm_natCast_cpow_of_pos (by lia),Complex.neg_re]
 exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)
lemma qia (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (e:S->ℕ):Ideal.absNorm (∏ p_∈S.attach,p_.1.1^e p_) = ∏ p_∈S.attach,Ideal.absNorm p_.1.1^e p_:=by
 rw [map_prod]
 exact Finset.prod_congr rfl fun p_ _=>map_pow Ideal.absNorm p_.1.1 (e p_)
lemma qdc {s:ℂ} (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (e:S->ℕ):(∏ p_∈S.attach,(Ideal.absNorm p_.1.1:ℂ)^(-(e p_:ℂ)*s)) = (Ideal.absNorm (∏ p_∈S.attach,p_.1.1^e p_):ℂ)^(-s):=by
 have hinner:∀ p_∈S.attach,
   (Ideal.absNorm p_.1.1:ℂ)^(-(e p_:ℂ)*s) =
    ((Ideal.absNorm p_.1.1^e p_:ℕ):ℂ)^(-s):=fun p_ _=>by
  rw [Nat.cast_pow,<- Complex.natCast_cpow_natCast_mul]
  ring_nf
 rw [Finset.prod_congr rfl hinner,qn9,qia]
private instance instFiniteAbsNormFiber (n:ℕ):Finite {I:qv L // Ideal.absNorm I.1=n}:=
 Set.Finite.to_subtype (s:={I:qv L | Ideal.absNorm I.1=n}) <| Set.Finite.of_finite_image (f:=fun I:qv L=>I.1)
  ((Ideal.finite_setOfPred_absNorm_eq (S:=𝓞 L) n).subset (by rintro _ ⟨⟨I,hI⟩,hmem,rfl⟩;exact hmem))
  (fun _ _ _ _=>Subtype.ext)
lemma qkq {M:Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M] [IsTopologicalAddGroup M] (n:ℕ) (g:ℕ->M):(∑' y:{I:qv L // Ideal.absNorm I.1=n},g (Ideal.absNorm y.1.1)) = q2 L n • g n:=
 (tsum_congr fun y:{I:qv L // Ideal.absNorm I.1=n}=>by rw [y.2]).trans
   (tsum_const (g n))
lemma zr {s:ℂ} (hs:1 < s.re):HasSum (fun I:qv L=>(Ideal.absNorm I.1:ℂ)^(-s)) (NumberField.dedekindZeta L s):=by
 classical
 set e:=Equiv.sigmaFiberEquiv (fun I:qv L=>Ideal.absNorm I.1)
 have hval:∀ n:ℕ,(∑' y:{I:qv L // Ideal.absNorm I.1=n},
     (Ideal.absNorm (y.1).1:ℂ)^(-s))=(q2 L n:ℂ)*(n:ℂ)^(-s) :=
   fun n=>by rw [qkq L n fun k=>(k:ℂ)^(-s),nsmul_eq_mul]
 have hnorm:∀ n:ℕ,(∑' y:{I:qv L // Ideal.absNorm I.1=n},
     ‖(Ideal.absNorm (y.1).1:ℂ)^(-s)‖)=‖(q2 L n:ℂ)*(n:ℂ)^(-s)‖ :=
   fun n=>by
     rw [qkq L n fun k=>‖(k:ℂ)^(-s)‖,nsmul_eq_mul,norm_mul,
       Complex.norm_natCast]
 have hsummable:Summable fun I:qv L=>‖(Ideal.absNorm I.1:ℂ)^(-s)‖:=by
   rw [<- e.summable_iff]
   refine (summable_sigma_of_nonneg (fun _=>norm_nonneg _)).mpr ⟨fun _=>Summable.of_finite,?_⟩
   exact (qc5 L hs).congr fun n=>(hnorm n).symm
 have hsummable_sigma:Summable fun p:Σ n,{I:qv L // Ideal.absNorm I.1=n} =>
     (Ideal.absNorm (e p).1:ℂ)^(-s) :=
   (e.summable_iff (f:=fun I:qv L=>(Ideal.absNorm I.1:ℂ)^(-s))).mpr
     hsummable.of_norm
 have hval_sum:(∑' I:qv L,(Ideal.absNorm I.1:ℂ)^(-s))
     = NumberField.dedekindZeta L s:=by
   rw [qdg L hs,
     <- e.tsum_eq (fun I=>(Ideal.absNorm I.1:ℂ)^(-s)),hsummable_sigma.tsum_sigma]
   exact tsum_congr hval
 exact hval_sum ▸ hsummable.of_norm.hasSum
open UniqueFactorizationMonoid in
lemma qi0 (p_ q_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (n:ℕ):factorization (p_.1^n) q_.1=if q_=p_ then n else 0:=by
 rw [factorization_pow,Finsupp.smul_apply,smul_eq_mul,factorization_eq_count,
  normalizedFactors_irreducible (Ideal.prime_of_isPrime p_.2.2 p_.2.1).irreducible,
  normalize_eq,Multiset.count_singleton]
 split_ifs <;> simp_all [Subtype.ext_iff]
open UniqueFactorizationMonoid in
lemma qgo (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (e:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}->ℕ) (q_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}):factorization (∏ p_∈S.attach,p_.1.1^e p_.1) q_.1 = ∑ p_∈S.attach,factorization (p_.1.1^e p_.1) q_.1:=by
 classical
 induction S using Finset.induction with
 | empty=>rw [Finset.attach_empty,Finset.prod_empty,Finset.sum_empty,factorization_one,
     Finsupp.coe_zero,Pi.zero_apply]
 | insert a s ha ih =>
   rw [Finset.attach_insert,Finset.prod_insert,Finset.sum_insert,
     factorization_mul (pow_ne_zero _ a.2.2)
       (Finset.prod_ne_zero_iff.mpr (fun p_ _=>pow_ne_zero _ p_.1.2.2)),Finsupp.add_apply,
     Finset.prod_image (fun x _ y _ h=>Subtype.ext (by simpa using h)),
     Finset.sum_image (fun x _ y _ h=>Subtype.ext (by simpa using h)),ih] <;>
   . rw [Finset.mem_image]
     rintro ⟨x,-,hx⟩
     exact ha ((Subtype.mk.inj hx) ▸ x.2)
open UniqueFactorizationMonoid in
lemma qh6 (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (e:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}->ℕ) (q_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}):factorization (∏ p_∈S.attach,p_.1.1^e p_.1) q_.1=if q_∈S then e q_ else 0:=by
 classical
 rw [qgo L S e q_]
 simp_rw [qi0 L]
 by_cases hq_:q_∈S
 . rw [if_pos hq_,Finset.sum_eq_single (⟨q_,hq_⟩:{x // x∈S})]
   . rw [if_pos rfl]
   . rintro b _ hb
     rw [if_neg (fun h=>hb (Subtype.ext h.symm))]
   . exact fun h=>absurd (Finset.mem_attach S _) h
 . rw [if_neg hq_,Finset.sum_eq_zero]
   rintro ⟨b,hb⟩ -
   rw [if_neg (fun h:q_=b=>hq_ (h.symm ▸ hb))]
open UniqueFactorizationMonoid in
noncomputable def qkf (a_:qv L):Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}:=
 (normalizedFactors a_.1).toFinset.attach.map
   (⟨fun p:{x // x∈(normalizedFactors a_.1).toFinset}=>(⟨p.1,by
       have hp:=p.2
       rw [Multiset.mem_toFinset] at hp
       exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
         (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
       {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}),
     fun a b h=>Subtype.ext (congrArg
       (fun x:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}=>(x:Ideal (𝓞 L))) h)⟩ :
     {x // x∈(normalizedFactors a_.1).toFinset} ↪ {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥})
open UniqueFactorizationMonoid in
lemma qnq (a_:qv L) (p:Ideal (𝓞 L)) (hp:p∈normalizedFactors a_.1):∃ p_∈qkf L a_,p_.1=p:=by
 refine ⟨⟨p,⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
  (prime_of_normalized_factor p hp).ne_zero⟩⟩,?_,rfl⟩
 rw [qkf,Finset.mem_map]
 exact ⟨⟨p,by rwa [Multiset.mem_toFinset]⟩,Finset.mem_attach _ _,rfl⟩
open UniqueFactorizationMonoid in
lemma qej (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (f:S →₀ ℕ) (q_:S):factorization (∏ p_∈S.attach,p_.1.1^f p_) q_.1.1=f q_:=by
 classical
 have hprod:(∏ p_∈S.attach,p_.1.1^(fun q=>if h:q∈S then f ⟨q,h⟩ else 0) p_.1)
   = ∏ p_∈S.attach,p_.1.1^f p_ :=
  Finset.prod_congr rfl fun p_ _=>by simp only [dif_pos p_.2]
 rw [<- hprod,qh6 L S
  (fun q=>if h:q∈S then f ⟨q,h⟩ else 0) q_.1,if_pos q_.2,dif_pos q_.2]
open UniqueFactorizationMonoid in
lemma qll (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (a_:qv L) (hsupp:∀ p∈normalizedFactors a_.1,∃ p_∈S,p_.1=p):(∏ p_∈S.attach,p_.1.1^(normalizedFactors a_.1).count p_.1.1)=a_.1:=by
 classical
 rw [show (∏ p_∈S.attach,p_.1.1^(normalizedFactors a_.1).count p_.1.1)
   = ∏ p∈S.image (fun p_=>p_.1),p^(normalizedFactors a_.1).count p by
  rw [Finset.prod_image (fun x _ y _ h=>Subtype.ext h),<- Finset.prod_attach S
   (fun p=>p.1^(normalizedFactors a_.1).count p.1)]]
 rw [<- Finset.prod_subset (s₁:=(normalizedFactors a_.1).toFinset)
  (s₂:=S.image (fun p_=>p_.1))
  (fun p hp=>by
   rw [Multiset.mem_toFinset] at hp
   obtain ⟨p_,hp_S,rfl⟩:=hsupp p hp
   exact Finset.mem_image.mpr ⟨p_,hp_S,rfl⟩)
  (fun p _ hp=>by
   rw [Multiset.mem_toFinset] at hp
   rw [Multiset.count_eq_zero_of_notMem hp,pow_zero])]
 conv_rhs=>rw [<- finprod_pow_count_eq_of_subsingleton_units a_.2]
 exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
  intro p hp
  simp only [Function.mem_mulSupport] at hp
  rw [Finset.mem_coe,Multiset.mem_toFinset]
  by_contra hc
  rw [Multiset.count_eq_zero_of_notMem hc,pow_zero] at hp
  exact hp rfl)).symm
omit [NumberField L] in
lemma qml (w:Ideal (𝓞 L)->ℂ) (qol:w ⊤=1) (hw_mul:∀ {a_ b_:Ideal (𝓞 L)},a_≠⊥->b_≠⊥->w (a_*b_)=w a_*w b_) (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (e:S->ℕ):w (∏ p_∈S.attach,p_.1.1^e p_)=∏ p_∈S.attach,(w p_.1.1)^e p_:=by
 classical
 have wpow:∀ (p_:Ideal (𝓞 L)) (_:p_≠⊥) (k:ℕ),w (p_^k)=(w p_)^k:=by
   intro p_ hp_ k
   induction k with
   | zero=>simpa using qol
   | succ n ih=>rw [pow_succ,hw_mul (pow_ne_zero _ hp_) hp_,ih,pow_succ]
 have key:∀ T:Finset S,w (∏ p_∈T,p_.1.1^e p_)=∏ p_∈T,(w p_.1.1)^e p_:=by
   intro T
   induction T using Finset.induction with
   | empty=>simpa using qol
   | insert a t ha ih =>
     rw [Finset.prod_insert ha,Finset.prod_insert ha,
       hw_mul (pow_ne_zero _ a.1.2.2)
         (Finset.prod_ne_zero_iff.mpr (fun p_ _=>pow_ne_zero _ p_.1.2.2)),
       wpow a.1.1 a.1.2.2,ih]
 exact key S.attach
lemma qgf {s:ℂ} (hs:1 < s.re) (w:Ideal (𝓞 L)->ℂ) (qol:w ⊤=1) (hw_mul:∀ {a_ b_:Ideal (𝓞 L)},a_≠⊥->b_≠⊥->w (a_*b_)=w a_*w b_) (hw_norm:∀ a_,‖w a_‖<=1) (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (idealOfExp:(S →₀ ℕ)->qv L) (hidealOfExp:∀ e:S →₀ ℕ, (idealOfExp e).1=∏ p_∈S.attach,p_.1.1^e p_) (hinj:Function.Injective idealOfExp):(∏ p_∈S,(1-w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹) = ∑' a_:Set.range idealOfExp, w a_.1.1*(Ideal.absNorm a_.1.1:ℂ)^(-s):=by
 classical
 have hg:∀ p_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥},
     ‖w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s)‖ < 1:=fun p_ =>
   ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
     (qbj L hs p_)
 have hHS:=(qed
   (fun p_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥} =>
     w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s)) hg S).2
 have hsummand:∀ e:S →₀ ℕ,
     (∏ p_∈S.attach,(w p_.1.1*(Ideal.absNorm p_.1.1:ℂ)^(-s))^e p_)
       = w (idealOfExp e).1*(Ideal.absNorm (idealOfExp e).1:ℂ)^(-s):=fun e=>by
   simp_rw [mul_pow]
   rw [Finset.prod_mul_distrib,
     show (∏ p_∈S.attach,((Ideal.absNorm p_.1.1:ℂ)^(-s))^e p_)
       = ∏ p_∈S.attach,(Ideal.absNorm p_.1.1:ℂ)^(-(e p_:ℂ)*s) from
     Finset.prod_congr rfl fun p_ _=>by
       rw [<- Complex.cpow_nat_mul]
       ring_nf,
     qdc L S (fun p_=>e p_),
     <- qml L w qol hw_mul S (fun p_=>e p_),hidealOfExp e]
 have hHS':HasSum
     (fun e:S →₀ ℕ=>w (idealOfExp e).1*(Ideal.absNorm (idealOfExp e).1:ℂ)^(-s))
     (∏ p_∈S,(1-w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹):=by
   have hbase:=(Finsupp.equivFunOnFinite (α:=S) (M:=ℕ)).hasSum_iff.mpr hHS
   refine hbase.congr_fun fun e=>?_
   simp only [Function.comp_apply,Finsupp.equivFunOnFinite_apply]
   exact (hsummand e).symm
 rw [<- hHS'.tsum_eq]
 exact (tsum_range
   (fun a_:qv L=>w a_.1*(Ideal.absNorm a_.1:ℂ)^(-s)) hinj).symm
open UniqueFactorizationMonoid in
lemma qid {s:ℂ} (hs:1 < s.re) (w:Ideal (𝓞 L)->ℂ) (qol:w ⊤=1) (hw_mul:∀ {a_ b_:Ideal (𝓞 L)},a_≠⊥->b_≠⊥->w (a_*b_)=w a_*w b_) (hw_norm:∀ a_,‖w a_‖<=1):(∏' p_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}, (1-w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹) = ∑' a_:qv L,w a_.1*(Ideal.absNorm a_.1:ℂ)^(-s):=by
 classical
 set P:={p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}
 set Dw:qv L->ℂ:=fun a_=>w a_.1*(Ideal.absNorm a_.1:ℂ)^(-s) with hDw
 set idealOfExp:(S:Finset P)->(S →₀ ℕ)->qv L :=
   fun S e=>⟨∏ p_∈S.attach,p_.1.1^e p_,
     Finset.prod_ne_zero_iff.mpr (fun p_ _=>pow_ne_zero _ p_.1.2.2)⟩ with hidealOfExp
 have hnormD:Summable fun a_:qv L=>‖Dw a_‖:=by
   refine ((zr L hs).summable.norm).of_nonneg_of_le
     (fun _=>norm_nonneg _) (fun a_=>?_)
   rw [hDw]
   exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
 have hinj:∀ S:Finset P,Function.Injective (idealOfExp S):=by
   intro S e e' h
   rw [hidealOfExp,Subtype.mk.injEq] at h
   ext q_
   rw [<- qej L S e q_,<- qej L S e' q_,h]
 have hmem:∀ (S:Finset P) (a_:qv L),
     (∀ p∈normalizedFactors a_.1,∃ p_∈S,p_.1=p) →
     a_∈Set.range (idealOfExp S):=by
   intro S a_ hsupp
   refine ⟨Finsupp.onFinset S.attach
     (fun p_=>(normalizedFactors a_.1).count p_.1.1) (by simp),?_⟩
   rw [hidealOfExp,Subtype.ext_iff]
   simpa only [Finsupp.onFinset_apply] using qll L S a_ hsupp
 have hpartial:∀ S:Finset P,
     (∏ p_∈S,(1-w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹)
       = ∑' a_:Set.range (idealOfExp S),Dw a_.1:=by
   intro S
   exact qgf L hs w qol hw_mul hw_norm S (idealOfExp S)
     (fun e=>rfl) (hinj S)
 refine HasProd.tprod_eq ?_
 rw [HasProd,SummationFilter.unconditional,Metric.tendsto_atTop]
 intro ε hε
 obtain ⟨F,hF⟩:=((tendsto_tsum_compl_atTop_zero (fun a_=>‖Dw a_‖)).eventually
   (gt_mem_nhds hε)).exists
 refine ⟨F.biUnion (qkf L),fun S hS=>?_⟩
 have hF_sub:∀ a_∈F,a_∈Set.range (idealOfExp S):=by
   intro a_ ha_F
   refine hmem S a_ fun p hp=>?_
   obtain ⟨p_,hp_,rfl⟩:=qnq L a_ p hp
   exact ⟨p_,hS (Finset.mem_biUnion.mpr ⟨a_,ha_F,hp_⟩),rfl⟩
 rw [dist_eq_norm,hpartial S]
 have hsplit:∑' a_:qv L,Dw a_ =
     (∑' a_:Set.range (idealOfExp S),Dw a_.1) +
       ∑' a_:↥(Set.range (idealOfExp S))ᶜ,Dw a_.1 :=
   (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
 rw [hsplit,sub_add_cancel_left,norm_neg]
 refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
 refine lt_of_le_of_lt ?_ hF
 refine (hnormD.subtype _).tsum_le_tsum_of_inj
   (fun a_:↥(Set.range (idealOfExp S))ᶜ =>
     (⟨a_.1,fun h=>a_.2 (hF_sub a_.1 h)⟩:{x // x ∉ F}))
   (fun x y h=>Subtype.ext (congrArg (fun z:{x // x ∉ F}=>(z:qv L)) h))
   (fun _ _=>norm_nonneg _) (fun _=>le_rfl) (hnormD.subtype _)
open UniqueFactorizationMonoid in
lemma qar {s:ℂ} (hs:1 < s.re):NumberField.dedekindZeta L s = ∏' p_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}, (1-(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹:=by
 have hw:=qid L hs (fun _=>1) (by simp) (by simp) (by simp)
 simp only [one_mul] at hw
 exact (hw.trans (zr L hs).tsum_eq).symm
end E0
end C0
namespace L0
open NumberField Complex
open scoped Topology
abbrev q8 (K:Type*) [Field K] [NumberField K] :=
 {P:Ideal (𝓞 K) // P.IsPrime/\P≠⊥}
lemma qbk (K:Type*) [Field K] [NumberField K]
   {s:ℂ} (hs:1 < s.re):Summable (fun P:q8 K =>
     -log (1-(Ideal.absNorm P.1:ℂ)^(-s))):=by
 let inc (P:q8 K):C0.qv K:=⟨P.val,P.property.2⟩
 have hi:Function.Injective inc:=fun _ _ h=>Subtype.ext (congrArg (fun J:C0.qv K=>J.val) h)
 exact ((C0.zr K hs).summable.comp_injective hi).clog_one_sub.neg
lemma zb (K:Type*) [Field K] [NumberField K]
   {s:ℂ} (hs:1 < s.re):dedekindZeta K s =
     exp (∑' P:q8 K,-log (1-(Ideal.absNorm P.1:ℂ)^(-s))):=by
 have hn (P:q8 K):1-(Ideal.absNorm P.1:ℂ)^(-s)≠0:=by
   intro h
   have hh:=C0.qbj K hs P
   rw [<- sub_eq_zero.mp h,norm_one] at hh
   exact hh.false
 have H:=(qbk K hs).hasSum.cexp.tprod_eq
 simpa only [C0.qar K hs,
   Function.comp_apply,exp_neg,exp_log (hn _)] using H
lemma qfp (K:Type*) [Field K] [NumberField K] {s:ℂ} (hs:1 < s.re):dedekindZeta K s≠0:=by
 rw [zb K hs]
 exact exp_ne_zero _
lemma qlq (K:Type*) [Field K] [NumberField K] (σ t:ℝ) (hσ:1 < σ):1<=‖dedekindZeta K σ^3*dedekindZeta K (σ+I*t)^4 * dedekindZeta K (σ+2*I*t)‖:=by
 let n (P:q8 K):=Ideal.absNorm P.val
 let a (P:q8 K):=(n P:ℝ)^(-σ)
 let z (P:q8 K):=(n P:ℂ)^(-(I*t))
 have hn (P:q8 K):n P≠0:=fun h=>P.property.2 (Ideal.absNorm_eq_zero_iff.mp h)
 have ha₀ (P:q8 K):0<=a P:=Real.rpow_nonneg (Nat.cast_nonneg _) _
 have hA (P:q8 K):(a P:ℂ)=(n P:ℂ)^(-(σ:ℂ)):=by
  simp only [a,ofReal_cpow (Nat.cast_nonneg _),ofReal_neg,ofReal_natCast]
 have hB (P:q8 K):(a P:ℂ)*z P=(n P:ℂ)^(-(σ+I*t)):=by
  rw [hA,neg_add,cpow_add _ _ (Nat.cast_ne_zero.mpr (hn P))]
 have hC (P:q8 K):(a P:ℂ)*z P^2=(n P:ℂ)^(-(σ+2*I*t)):=by
  rw [hA,neg_add,cpow_add _ _ (Nat.cast_ne_zero.mpr (hn P)),
   show -(2*I*t)=(2:ℕ)*-(I*t) by ring,cpow_nat_mul]
 have ha₁ (P:q8 K):a P < 1:=by
  rw [<- Complex.norm_of_nonneg (ha₀ P),hA]
  exact C0.qbj K hσ P
 have hz (P:q8 K):‖z P‖=1:=by
  change ‖(n P:ℂ)^(-(I*t))‖=1
  rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (hn P))]
  simp
 have hs₁:1 < ((σ:ℂ)+I*t).re:=by simpa using hσ
 have hs₂:1 < ((σ:ℂ)+2*I*t).re:=by simpa [mul_re] using hσ
 rw [zb K hσ,zb K hs₁,
  zb K hs₂]
 have hh:=qkd a z ha₀ ha₁ hz
  (by simpa only [hA,n] using qbk K (s:=(σ:ℂ)) hσ)
  (by simpa only [hB,n] using qbk K hs₁)
  (by simpa only [hC,n] using qbk K hs₂)
 simp only [hB,hC] at hh
 simpa only [hA,n] using hh
end L0
namespace D0
open MeasureTheory Complex NumberField
open scoped ENNReal NNReal
variable (K:Type*) [Field K] [NumberField K]
lemma v9 {p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}}:Ideal.absNorm p_.1≠0:=
 fun h=>p_.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
lemma qk6 {p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}}:Ideal.absNorm p_.1≠1:=
 fun h=>p_.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
lemma qag {p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}}:2<=Ideal.absNorm p_.1:=by
 have h0:Ideal.absNorm p_.1≠0:=v9 K
 have h1:Ideal.absNorm p_.1≠1:=qk6 K
 omega
lemma zl {p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}}:(2:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by
 exact_mod_cast qag (K:=K) (p_:=p_)
lemma qc9 {p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}} {σ:ℝ} (hσ:1 < σ):2*(Ideal.absNorm p_.1:ℝ)^(-σ) < 1:=by
 have hN2:(2:ℝ)<=(Ideal.absNorm p_.1:ℝ):=zl K
 have hmono:2*(Ideal.absNorm p_.1:ℝ)^(-σ)<=2*(2:ℝ)^(-σ):=by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Real.rpow_neg (by linarith),Real.rpow_neg (by norm_num)]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)
   (Real.rpow_pos_of_pos (by norm_num) _)).mpr
    (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
 have h2s:(2:ℝ)*(2:ℝ)^(-σ) < 1:=by
  have hs2:(2:ℝ)^(-σ) < (2:ℝ)^(-(1:ℝ)) :=
   Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_neg_one] at hs2
  norm_num at hs2
  linarith
 linarith
lemma qfy {σ:ℝ} (hσ:1 < σ):Summable (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} => (Ideal.absNorm p_.1:ℝ)^(-σ)):=by
 have hσsum:Summable (fun I:C0.qv K =>
     (Ideal.absNorm I.1:ℝ)^(-σ)):=by
   have h1:=(C0.zr K
     (s:=((σ:ℝ):ℂ)) (by simpa using hσ)).summable
   have h1':Summable (fun I:C0.qv K =>
       (((Ideal.absNorm I.1:ℝ)^(-σ):ℝ):ℂ)):=by
     refine h1.congr (fun I=>?_)
     rw [show ((Ideal.absNorm I.1:ℕ):ℂ)=(((Ideal.absNorm I.1:ℝ)):ℂ) by
         push_cast;ring,
       show -(((σ:ℝ)):ℂ)=(((-σ:ℝ)):ℂ) by push_cast;ring,
       <- Complex.ofReal_cpow (Nat.cast_nonneg _)]
   exact Complex.summable_ofReal.mp h1'
 have hinj:Function.Injective
     (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} =>
       (⟨p_.1,p_.2.2⟩:C0.qv K)):=by
   intro p_ q_ h
   have h':(⟨p_.1,p_.2.2⟩:C0.qv K)=⟨q_.1,q_.2.2⟩:=h
   exact Subtype.ext (Subtype.mk_eq_mk.mp h')
 exact (hσsum.comp_injective hinj).congr (fun p_=>rfl)
lemma qdv {σ:ℝ} (hσ:1 < σ):Summable (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} => Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-σ)):=by
 set δ:ℝ:=(σ - 1)/2 with hδ
 have hδpos:0 < δ:=by rw [hδ];linarith
 have hexp:1 < σ - δ:=by rw [hδ];linarith
 refine Summable.of_nonneg_of_le (fun p_=>?_) (fun p_=>?_)
   ((qfy K hexp).mul_left (1/δ))
 . have hN:(1:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (v9 K)
   have:=Real.log_nonneg hN
   positivity
 . have hN:(1:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (v9 K)
   have hNpos:(0:ℝ) < (Ideal.absNorm p_.1:ℝ):=by linarith
   have hlog:Real.log (Ideal.absNorm p_.1)<=(Ideal.absNorm p_.1:ℝ)^δ/δ:=by
     have h1:Real.log ((Ideal.absNorm p_.1:ℝ)^δ)
         <= (Ideal.absNorm p_.1:ℝ)^δ - 1 :=
       Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos δ)
     rw [Real.log_rpow hNpos] at h1
     refine (le_div_iff₀ hδpos).mpr ?_
     have h3:(0:ℝ)<=(Ideal.absNorm p_.1:ℝ)^δ:=(Real.rpow_pos_of_pos hNpos δ).le
     nlinarith
   calc Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-σ)
       <= ((Ideal.absNorm p_.1:ℝ)^δ/δ)*(Ideal.absNorm p_.1:ℝ)^(-σ) :=
         mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hNpos.le _)
     _=(1/δ)*((Ideal.absNorm p_.1:ℝ)^δ*(Ideal.absNorm p_.1:ℝ)^(-σ)):=by
         ring
     _=(1/δ)*(Ideal.absNorm p_.1:ℝ)^(-(σ - δ)):=by
         rw [<- Real.rpow_add hNpos,show δ+-σ=-(σ - δ) by ring]
lemma qlz {c:ℂ} (hc:c≠0) (z:ℂ):logDeriv (fun w=>(1-c^(-w))⁻¹) z = -(Complex.log c*c^(-z)/(1-c^(-z))):=by
 have hinner_deriv:HasDerivAt (fun w:ℂ=>1-c^(-w))
   (Complex.log c*c^(-z)) z:=by
  have h1:HasDerivAt (fun w:ℂ=>-w) (-1:ℂ) z:=(hasDerivAt_id z).neg
  have h2:=h1.const_cpow (c:=c) (Or.inl hc)
  have h3:=h2.const_sub 1
  rw [show -(c^(-z)*Complex.log c*(-1))=Complex.log c*c^(-z) by ring] at h3
  exact h3
 have hinner_diff:DifferentiableAt ℂ (fun w:ℂ=>1-c^(-w)) z :=
  hinner_deriv.differentiableAt
 have hfun:(fun w:ℂ=>(1-c^(-w))⁻¹)
   = fun w:ℂ=>(fun v:ℂ=>1-c^(-v)) w^(-1:ℤ):=by
  funext w
  rw [zpow_neg_one]
 rw [hfun,logDeriv_fun_zpow hinner_diff]
 have hld:logDeriv (fun w:ℂ=>1-c^(-w)) z
   = Complex.log c*c^(-z)/(1-c^(-z)):=by
  rw [logDeriv_apply,hinner_deriv.deriv]
 rw [hld]
 push_cast
 ring
lemma qju {S:Set ℂ} (hS:IsCompact S) (hne:S.Nonempty) (hsub:S⊆{z:ℂ | 1 < z.re}):∃ σ₀:ℝ,1 < σ₀/\∀ x∈S,σ₀<=x.re:=by
 obtain ⟨z₀,hz₀S,hz₀min⟩:=hS.exists_isMinOn hne
  (Complex.continuous_re.continuousOn)
 exact ⟨z₀.re,hsub hz₀S,fun x hx=>hz₀min hx⟩
lemma qi4 (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) {x:ℂ} {σ₀:ℝ} (h1:1 < σ₀) (h2:σ₀<=x.re):‖(1-(Ideal.absNorm p_.1:ℂ)^(-x))⁻¹ - 1‖ <= 2*(Ideal.absNorm p_.1:ℝ)^(-σ₀):=by
 have hne0:Ideal.absNorm p_.1≠0:=v9 K
 have hN2:(2:ℝ)<=(Ideal.absNorm p_.1:ℝ):=zl K
 have hnorm:‖(Ideal.absNorm p_.1:ℂ)^(-x)‖=(Ideal.absNorm p_.1:ℝ)^(-x.re):=by
   rw [Complex.norm_natCast_cpow_of_pos (by omega),Complex.neg_re]
 have hle:‖(Ideal.absNorm p_.1:ℂ)^(-x)‖<=(Ideal.absNorm p_.1:ℝ)^(-σ₀):=by
   rw [hnorm]
   exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
 have hhalf:‖(Ideal.absNorm p_.1:ℂ)^(-x)‖<=1/2:=by
   refine le_trans hle ?_
   have hstep1:(Ideal.absNorm p_.1:ℝ)^(-σ₀)<=(2:ℝ)^(-σ₀):=by
     rw [Real.rpow_neg (by linarith),Real.rpow_neg (by norm_num)]
     refine (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)
       (Real.rpow_pos_of_pos (by norm_num) _)).mpr ?_
     exact Real.rpow_le_rpow (by norm_num) hN2 (by linarith)
   have hstep2:(2:ℝ)^(-σ₀)<=(2:ℝ)^(-(1:ℝ)) :=
     Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
   have hstep3:(2:ℝ)^(-(1:ℝ))=1/2:=by
     rw [Real.rpow_neg_one]
     norm_num
   calc (Ideal.absNorm p_.1:ℝ)^(-σ₀)<=(2:ℝ)^(-σ₀):=hstep1
     _<=(2:ℝ)^(-(1:ℝ)):=hstep2
     _=1/2:=hstep3
 set w:ℂ:=(Ideal.absNorm p_.1:ℂ)^(-x) with hwdef
 have hfac_ne:(1:ℂ)-w≠0:=by
   intro h0
   have h1':w=1:=by linear_combination -h0
   rw [h1'] at hhalf
   norm_num at hhalf
 have hid:(1-w)⁻¹ - 1=w*(1-w)⁻¹:=by
   field_simp
   ring
 rw [hid,norm_mul]
 have hlow:(1:ℝ)/2<=‖1-w‖:=by
   have h1':‖(1:ℂ)‖ - ‖w‖<=‖1-w‖:=norm_sub_norm_le _ _
   rw [norm_one] at h1'
   linarith
 have hinv:‖(1-w)⁻¹‖<=2:=by
   rw [norm_inv]
   rw [show (2:ℝ)=(1/2)⁻¹ by norm_num]
   refine (inv_le_inv₀ ?_ (by norm_num)).mpr hlow
   linarith
 calc ‖w‖*‖(1-w)⁻¹‖<=(Ideal.absNorm p_.1:ℝ)^(-σ₀)*2 :=
       mul_le_mul hle hinv (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
   _=2*(Ideal.absNorm p_.1:ℝ)^(-σ₀):=by ring
lemma qc6 :
   MultipliableLocallyUniformlyOn
     (fun (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) (z:ℂ) =>
       (1-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹)
     {z:ℂ | 1 < z.re}:=by
 have hfun:(fun (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) (z:ℂ) =>
     (1-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹)
     = fun p_ z=>1+((1-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹ - 1):=by
   funext p_ z
   ring
 rw [hfun]
 refine ⟨fun z=>∏' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
   (1+((1-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹ - 1)),?_⟩
 refine hasProdLocallyUniformlyOn_of_forall_compact
   (isOpen_lt continuous_const Complex.continuous_re) ?_
 intro S hsub hcS
 rcases S.eq_empty_or_nonempty with hN | hN
 . simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn,hN] using tendstoUniformlyOn_empty
 obtain ⟨σ₀,hσ₀,hσ₀min⟩:=qju hcS hN hsub
 have hnonvan:∀ (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}),∀ x∈S,
     (1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-x)≠0:=by
   intro p_ x hx h0
   have hb:=qi4 K p_ hσ₀ (hσ₀min x hx)
   rw [h0] at hb
   simp only [inv_zero,zero_sub,norm_neg,norm_one] at hb
   linarith [qc9 K (p_:=p_) hσ₀]
 have hsum_u:Summable (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} =>
     2*(Ideal.absNorm p_.1:ℝ)^(-σ₀)) :=
   (qfy K hσ₀).mul_left 2
 refine hsum_u.hasProdUniformlyOn_one_add hcS ?_ ?_
 . refine Filter.Eventually.of_forall (fun p_ x hx=>?_)
   exact qi4 K p_ hσ₀ (hσ₀min x hx)
 . intro p_
   refine ContinuousOn.sub ?_ continuousOn_const
   refine ContinuousOn.inv₀ ?_ (fun x hx=>hnonvan p_ x hx)
   refine ContinuousOn.sub continuousOn_const ?_
   refine Continuous.continuousOn ?_
   refine Continuous.const_cpow continuous_neg ?_
   left
   intro h0
   have hne0:Ideal.absNorm p_.1≠0:=v9 K
   rw [show ((Ideal.absNorm p_.1:ℕ):ℂ)=0<->Ideal.absNorm p_.1=0 from
     Nat.cast_eq_zero] at h0
   exact hne0 h0
lemma qiw (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) {x:ℂ} (hx:1 < x.re):(1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-x)≠0:=by
 intro h0
 have hb:=qi4 K p_ hx (le_refl x.re)
 rw [h0] at hb
 simp only [inv_zero,zero_sub,norm_neg,norm_one] at hb
 linarith [qc9 K (p_:=p_) hx]
lemma ql7 (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) {x:ℂ} (hx:1 < x.re):‖((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-x))⁻¹‖<=2:=by
 have hb:=qi4 K p_ hx (le_refl x.re)
 have hsmall:2*(Ideal.absNorm p_.1:ℝ)^(-x.re)<=1 :=
   (qc9 K (p_:=p_) hx).le
 calc ‖((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-x))⁻¹‖
     <= ‖((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-x))⁻¹ - 1‖+‖(1:ℂ)‖ :=
       norm_le_norm_sub_add _ _
   _<=2*(Ideal.absNorm p_.1:ℝ)^(-x.re)+1:=by
       rw [norm_one]
       linarith [hb]
   _<=2:=by linarith
lemma qgi {s:ℂ} (hs:1 < s.re):-(logDeriv (NumberField.dedekindZeta K) s) = ∑' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}, Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s) / (1-(Ideal.absNorm p_.1:ℂ)^(-s)):=by
 have hUo:IsOpen {z:ℂ | 1 < z.re}:=isOpen_lt continuous_const Complex.continuous_re
 have hsU:s∈{z:ℂ | 1 < z.re}:=hs
 have hNcast:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     ((Ideal.absNorm p_.1:ℕ):ℂ)≠0:=by
   intro p_ h0
   have hne0:Ideal.absNorm p_.1≠0:=v9 K
   exact hne0 (Nat.cast_eq_zero.mp h0)
 have hf_ne:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     ((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹≠0 :=
   fun p_=>inv_ne_zero (qiw K p_ hs)
 have hd:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     DifferentiableOn ℂ (fun z=>((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹)
       {z:ℂ | 1 < z.re}:=by
   intro p_ z hz
   refine DifferentiableAt.differentiableWithinAt ?_
   refine DifferentiableAt.inv ?_ (qiw K p_ hz)
   refine DifferentiableAt.const_sub ?_ 1
   exact (differentiable_neg.differentiableAt).const_cpow (Or.inl (hNcast p_))
 have hclosed_bound:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     ‖-(Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s)
       / (1-(Ideal.absNorm p_.1:ℂ)^(-s)))‖
     <= 2*(Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-s.re)):=by
   intro p_
   have hne0:Ideal.absNorm p_.1≠0:=v9 K
   have hN1:(1:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0
   have hlogeq:‖Complex.log (Ideal.absNorm p_.1:ℂ)‖=Real.log (Ideal.absNorm p_.1):=by
     rw [show ((Ideal.absNorm p_.1:ℕ):ℂ)=(((Ideal.absNorm p_.1:ℝ)):ℂ) by
         push_cast;ring,
       <- Complex.ofReal_log (by linarith),Complex.norm_real,Real.norm_eq_abs,
       abs_of_nonneg (Real.log_nonneg hN1)]
   have hweq:‖(Ideal.absNorm p_.1:ℂ)^(-s)‖=(Ideal.absNorm p_.1:ℝ)^(-s.re):=by
     rw [Complex.norm_natCast_cpow_of_pos (by omega),Complex.neg_re]
   rw [norm_neg,norm_div,norm_mul,hlogeq,hweq]
   rw [div_eq_mul_inv,<- norm_inv]
   calc Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-s.re)
       * ‖((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹‖
       <= Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-s.re)*2:=by
         refine mul_le_mul_of_nonneg_left (ql7 K p_ hs) ?_
         have:=Real.log_nonneg hN1
         positivity
     _=2*(Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-s.re)):=by
         ring
 have hclosed_sum:Summable (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} =>
     -(Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s)
       / (1-(Ideal.absNorm p_.1:ℂ)^(-s)))):=by
   refine Summable.of_norm_bounded ?_ hclosed_bound
   exact (qdv K hs).mul_left 2
 have hld_eq:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     logDeriv (fun z=>((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹) s
       = -(Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s)
           / (1-(Ideal.absNorm p_.1:ℂ)^(-s))) :=
   fun p_=>qlz (hNcast p_) s
 have hm:Summable (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} =>
     logDeriv (fun z=>((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹) s) :=
   hclosed_sum.congr (fun p_=>(hld_eq p_).symm)
 have hnez:(∏' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     ((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹)≠0:=by
   rw [<- C0.qar K hs]
   exact L0.qfp K hs
 have hkey:=logDeriv_tprod_eq_tsum hUo hsU hf_ne hd hm
   (qc6 K) hnez
 have hev:NumberField.dedekindZeta K =ᶠ[nhds s]
     (fun z=>∏' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
       ((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹):=by
   filter_upwards [hUo.mem_nhds hsU] with z hz
   exact C0.qar K hz
 have hζld:logDeriv (NumberField.dedekindZeta K) s
     = logDeriv (fun z=>∏' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
         ((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹) s:=by
   rw [logDeriv_apply,logDeriv_apply,hev.deriv_eq,hev.eq_of_nhds]
 calc -(logDeriv (NumberField.dedekindZeta K) s)
     = -(∑' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
         logDeriv (fun z=>((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹) s):=by
       rw [hζld,hkey]
   _=∑' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
         -(logDeriv (fun z=>((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹) s) :=
       tsum_neg.symm
   _=∑' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
         Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s)
           / (1-(Ideal.absNorm p_.1:ℂ)^(-s)):=by
       refine tsum_congr (fun p_=>?_)
       rw [hld_eq p_,neg_neg]
lemma qcl {σ:ℝ} (hσ:1 < σ):Summable (fun pk:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} × ℕ => Real.log (Ideal.absNorm pk.1.1) * (Ideal.absNorm pk.1.1:ℝ)^(-(((pk.2+1:ℕ)):ℝ)*σ)):=by
 have hfacts:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     (2:ℝ)<=(Ideal.absNorm p_.1:ℝ):=fun p_=>zl K
 have hr:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     (0:ℝ)<=(Ideal.absNorm p_.1:ℝ)^(-σ)/\(Ideal.absNorm p_.1:ℝ)^(-σ) < 1:=by
   intro p_
   constructor
   . positivity
   . rw [Real.rpow_neg (by linarith [hfacts p_]),inv_lt_one_iff₀]
     right
     exact Real.one_lt_rpow_iff_of_pos (by linarith [hfacts p_]) |>.mpr
       (Or.inl ⟨by linarith [hfacts p_],by linarith⟩)
 have hnn:∀ pk:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} × ℕ,
     0<=Real.log (Ideal.absNorm pk.1.1)
       * (Ideal.absNorm pk.1.1:ℝ)^(-(((pk.2+1:ℕ)):ℝ)*σ):=by
   intro pk
   have h1:(1:ℝ)<=(Ideal.absNorm pk.1.1:ℝ):=by linarith [hfacts pk.1]
   have:=Real.log_nonneg h1
   positivity
 have hexp:∀ (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) (k:ℕ),
     (Ideal.absNorm p_.1:ℝ)^(-(((k+1:ℕ)):ℝ)*σ)
       = ((Ideal.absNorm p_.1:ℝ)^(-σ))^(k+1):=by
   intro p_ k
   rw [<- Real.rpow_natCast ((Ideal.absNorm p_.1:ℝ)^(-σ)) (k+1),
     <- Real.rpow_mul (by linarith [hfacts p_])]
   congr 1
   push_cast
   ring
 refine (summable_prod_of_nonneg hnn).mpr ⟨?_,?_⟩
 . intro p_
   exact (((summable_geometric_of_lt_one (hr p_).1 (hr p_).2).mul_left
       ((Ideal.absNorm p_.1:ℝ)^(-σ))).mul_left (Real.log (Ideal.absNorm p_.1))).congr
     (fun k=>by rw [hexp p_ k,pow_succ'])
 . -- the p_-sums are dominated by a constant multiple of log(Np_)·Np_^{-σ}
   have hval:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
       (∑' k:ℕ,Real.log (Ideal.absNorm p_.1)
         * (Ideal.absNorm p_.1:ℝ)^(-(((k+1:ℕ)):ℝ)*σ))
       <= (1-(2:ℝ)^(-σ))⁻¹*(Real.log (Ideal.absNorm p_.1)
           * (Ideal.absNorm p_.1:ℝ)^(-σ)):=by
     intro p_
     have h2σ:(2:ℝ)^(-σ) < 1:=by
       rw [Real.rpow_neg (by norm_num),inv_lt_one_iff₀]
       right
       exact Real.one_lt_rpow_iff_of_pos (by norm_num) |>.mpr
         (Or.inl ⟨by norm_num,by linarith⟩)
     have hmono:(Ideal.absNorm p_.1:ℝ)^(-σ)<=(2:ℝ)^(-σ):=by
       rw [Real.rpow_neg (by linarith [hfacts p_]),Real.rpow_neg (by norm_num)]
       refine (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith [hfacts p_]) _)
         (Real.rpow_pos_of_pos (by norm_num) _)).mpr ?_
       exact Real.rpow_le_rpow (by norm_num) (hfacts p_) (by linarith)
     have hsum:(∑' k:ℕ,Real.log (Ideal.absNorm p_.1)
         * (Ideal.absNorm p_.1:ℝ)^(-(((k+1:ℕ)):ℝ)*σ))
         = Real.log (Ideal.absNorm p_.1)*((Ideal.absNorm p_.1:ℝ)^(-σ)
           * (1-(Ideal.absNorm p_.1:ℝ)^(-σ))⁻¹):=by
       rw [show (fun k:ℕ=>Real.log (Ideal.absNorm p_.1)
           * (Ideal.absNorm p_.1:ℝ)^(-(((k+1:ℕ)):ℝ)*σ))
           = fun k:ℕ=>Real.log (Ideal.absNorm p_.1)
             * ((Ideal.absNorm p_.1:ℝ)^(-σ)
               * ((Ideal.absNorm p_.1:ℝ)^(-σ))^k) from
         funext (fun k=>by rw [hexp p_ k,pow_succ'])]
       rw [tsum_mul_left,tsum_mul_left,tsum_geometric_of_lt_one (hr p_).1 (hr p_).2]
     rw [hsum]
     have hlognn:0<=Real.log (Ideal.absNorm p_.1) :=
       Real.log_nonneg (by linarith [hfacts p_])
     have hinv:(1-(Ideal.absNorm p_.1:ℝ)^(-σ))⁻¹<=(1-(2:ℝ)^(-σ))⁻¹:=by
       refine (inv_le_inv₀ (by linarith [(hr p_).2]) (by linarith [h2σ,hmono])).mpr ?_
       linarith
     calc Real.log (Ideal.absNorm p_.1)*((Ideal.absNorm p_.1:ℝ)^(-σ)
           * (1-(Ideal.absNorm p_.1:ℝ)^(-σ))⁻¹)
         <= Real.log (Ideal.absNorm p_.1)*((Ideal.absNorm p_.1:ℝ)^(-σ)
           * (1-(2:ℝ)^(-σ))⁻¹):=by
           refine mul_le_mul_of_nonneg_left ?_ hlognn
           refine mul_le_mul_of_nonneg_left hinv (by positivity)
       _=(1-(2:ℝ)^(-σ))⁻¹*(Real.log (Ideal.absNorm p_.1)
           * (Ideal.absNorm p_.1:ℝ)^(-σ)):=by ring
   refine Summable.of_nonneg_of_le (fun p_=>?_) hval
     ((qdv K hσ).mul_left _)
   exact tsum_nonneg (fun k=>hnn (p_,k))
lemma qcu (s:ℂ) (hs:1 < s.re):Summable (fun pk:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} × ℕ => Complex.log (Ideal.absNorm pk.1.1:ℂ) * (Ideal.absNorm pk.1.1:ℂ)^(-(((pk.2+1:ℕ)):ℂ)*s)):=by
 have hfacts:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     2<=Ideal.absNorm p_.1:=fun p_=>qag K
 have hnorm:∀ (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) (k:ℕ),
     ‖Complex.log (Ideal.absNorm p_.1:ℂ)
       * (Ideal.absNorm p_.1:ℂ)^(-(((k+1:ℕ)):ℂ)*s)‖
     = Real.log (Ideal.absNorm p_.1)
       * (Ideal.absNorm p_.1:ℝ)^(-(((k+1:ℕ)):ℝ)*s.re):=by
   intro p_ k
   have h2:=hfacts p_
   have hN1:(1:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by
     exact_mod_cast (by omega:1<=Ideal.absNorm p_.1)
   have hlogeq:‖Complex.log (Ideal.absNorm p_.1:ℂ)‖=Real.log (Ideal.absNorm p_.1):=by
     rw [show ((Ideal.absNorm p_.1:ℕ):ℂ)=(((Ideal.absNorm p_.1:ℝ)):ℂ) by
         push_cast;ring,
       <- Complex.ofReal_log (by linarith),Complex.norm_real,Real.norm_eq_abs,
       abs_of_nonneg (Real.log_nonneg hN1)]
   rw [norm_mul,hlogeq,Complex.norm_natCast_cpow_of_pos (by omega)]
   congr 2
   rw [show (-(((k+1:ℕ)):ℂ)*s)=-((((k+1:ℕ)):ℝ):ℂ)*s by push_cast;ring]
   rw [neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
   ring
 have hsummable:Summable (fun pk:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} × ℕ =>
     Complex.log (Ideal.absNorm pk.1.1:ℂ)
       * (Ideal.absNorm pk.1.1:ℂ)^(-(((pk.2+1:ℕ)):ℂ)*s)):=by
   refine Summable.of_norm ?_
   refine (qcl K hs).congr (fun pk=>?_)
   exact (hnorm pk.1 pk.2).symm
 exact hsummable
lemma qeo {s:ℂ} (hs:1 < s.re):-(logDeriv (NumberField.dedekindZeta K) s) = ∑' pk:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} × ℕ, Complex.log (Ideal.absNorm pk.1.1:ℂ) * (Ideal.absNorm pk.1.1:ℂ)^(-(((pk.2+1:ℕ)):ℂ)*s):=by
 have hfacts:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     2<=Ideal.absNorm p_.1:=fun p_=>qag K
 have hsummable:=qcu K s hs
 have hslice:=fun P=>hsummable.prod_factor P
 rw [qgi K hs,hsummable.tsum_prod' hslice]
 refine tsum_congr (fun p_=>?_)
 set w:ℂ:=(Ideal.absNorm p_.1:ℂ)^(-s) with hw
 have hwlt:‖w‖ < 1:=by
   rw [hw,Complex.norm_natCast_cpow_of_pos (by have:=hfacts p_;omega),Complex.neg_re]
   have hN2:(2:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by exact_mod_cast hfacts p_
   rw [Real.rpow_neg (by linarith),inv_lt_one_iff₀]
   right
   exact Real.one_lt_rpow_iff_of_pos (by linarith) |>.mpr
     (Or.inl ⟨by linarith,by linarith⟩)
 have hgeom:(∑' k:ℕ,w^(k+1))=w/(1-w):=by
   rw [show (fun k:ℕ=>w^(k+1))=fun k:ℕ=>w*w^k from
     funext (fun k=>pow_succ' w k),tsum_mul_left,
     tsum_geometric_of_norm_lt_one hwlt,div_eq_mul_inv]
 have hcpow:∀ k:ℕ,(Ideal.absNorm p_.1:ℂ)^(-(((k+1:ℕ)):ℂ)*s)=w^(k+1):=by
   intro k
   rw [hw,show (-(((k+1:ℕ)):ℂ)*s)=(((k+1:ℕ)):ℂ)*(-s) by ring,
     Complex.cpow_nat_mul]
 calc Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s)
       / (1-(Ideal.absNorm p_.1:ℂ)^(-s))
     = Complex.log (Ideal.absNorm p_.1:ℂ)*(w/(1-w)):=by
       rw [hw,mul_div_assoc]
   _=Complex.log (Ideal.absNorm p_.1:ℂ)*∑' k:ℕ,w^(k+1):=by rw [hgeom]
   _=∑' k:ℕ,Complex.log (Ideal.absNorm p_.1:ℂ)*w^(k+1):=tsum_mul_left.symm
   _=∑' k:ℕ,Complex.log (Ideal.absNorm p_.1:ℂ)
         * (Ideal.absNorm p_.1:ℂ)^(-(((k+1:ℕ)):ℂ)*s):=by
       refine tsum_congr (fun k=>?_)
       rw [hcpow k]
end D0
namespace L0
open Ideal NumberField Filter
open scoped ArithmeticFunction.vonMangoldt Topology
def vd (K:Type*) [Field K] [NumberField K] (u:q8 K × ℕ):ℕ :=
 absNorm u.1.val^(u.2+1)
def qh (K:Type*) [Field K] [NumberField K] (n:ℕ):ℝ :=
 ∑' u:{u:q8 K × ℕ // vd K u=n},Real.log (absNorm u.val.1.val)
lemma v5 (K:Type*) [Field K] [NumberField K] (n:ℕ):0<=qh K n:=tsum_nonneg fun u =>
 Real.log_nonneg (by exact_mod_cast (D0.qag (K:=K)
  (p_:=u.val.1)).trans' (by decide:1<=2))
lemma qel (K:Type*) [Field K] [NumberField K] (u:q8 K × ℕ):(vd K u).minFac=absNorm (under ℤ u.1.val):=by
 have:u.1.val.IsPrime:=u.1.property.1
 have:NeZero u.1.val:=⟨u.1.property.2⟩
 have hp:=Nat.absNorm_under_prime u.1.val
 rw [vd,Nat.pow_minFac (by omega),
  <- Ideal.pow_inertiaDeg (absNorm (under ℤ u.1.val)) u.1.val,
  hp.pow_minFac (u.1.val.inertiaDeg_pos ℤ).ne']
lemma qdl (K:Type*) [Field K] [NumberField K] (n:ℕ):qh K n<=Module.finrank ℚ K*ArithmeticFunction.vonMangoldt n:=by
 classical
 let T:={u:q8 K × ℕ // vd K u=n}
 by_cases ht:Nonempty T
 swap
 . have:IsEmpty {u:q8 K × ℕ // vd K u=n}:=not_nonempty_iff.mp ht
   rw [qh,tsum_empty]
   exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
 let u₀:T:=Classical.choice ht
 let p:=n.minFac
 let p_:=Ideal.span {(p:ℤ)}
 have hp (u:T):p=absNorm (under ℤ u.val.1.val):=by
   simpa only [u.property] using qel K u.val
 have hp':p.Prime:=by
   have:u₀.val.1.val.IsPrime:=u₀.val.1.property.1
   have:NeZero u₀.val.1.val:=⟨u₀.val.1.property.2⟩
   rw [hp u₀]
   exact Nat.absNorm_under_prime _
 have:Fact p.Prime:=⟨hp'⟩
 have:p_.IsMaximal:=Int.ideal_span_isMaximal_of_prime p
 let inc (u:T):p_.primesOver (𝓞 K) :=
   ⟨u.val.1.val,u.val.1.property.1,by
     change u.val.1.val.LiesOver (Ideal.span {(p:ℤ)})
     rw [hp u]
     infer_instance⟩
 have hi:Function.Injective inc:=by
   rintro ⟨⟨P,i⟩,hi⟩ ⟨⟨Q,j⟩,hj⟩ e
   obtain rfl:P=Q:=Subtype.ext (congrArg (fun J:p_.primesOver (𝓞 K)=>J.val) e)
   have hpow:absNorm P.val^(i+1)=absNorm P.val^(j+1):=hi.trans hj.symm
   have:=Nat.pow_right_injective (D0.qag (K:=K) (p_:=P)) hpow
   congr 2
   omega
 have:Finite T:=Finite.of_injective inc hi
 have hpw (u:T):p^u.val.1.val.inertiaDeg ℤ=absNorm u.val.1.val:=by
   have:u.val.1.val.IsPrime:=u.val.1.property.1
   rw [hp u]
   exact Ideal.pow_inertiaDeg _ _
 have hv:ArithmeticFunction.vonMangoldt n=Real.log p:=by
   have:u₀.val.1.val.IsPrime:=u₀.val.1.property.1
   rw [<- u₀.property,vd,ArithmeticFunction.vonMangoldt_apply_pow (by omega),
     <- hpw u₀,ArithmeticFunction.vonMangoldt_apply_pow (u₀.val.1.val.inertiaDeg_pos ℤ).ne',
     ArithmeticFunction.vonMangoldt_apply_prime hp']
 let W (q:p_.primesOver (𝓞 K)):ℝ:=((q.val.ramificationIdx ℤ*q.val.inertiaDeg ℤ:ℕ):ℝ)*Real.log p
 have hlog:0<=Real.log p:=Real.log_nonneg (by exact_mod_cast hp'.one_le)
 have hsum:∑' q,W q=(Module.finrank ℚ K:ℝ)*Real.log p:=by
   rw [tsum_fintype]
   simp only [W,<- Finset.sum_mul,<- Nat.cast_sum,sum_ramification_inertia_eq_finrank,
     RingOfIntegers.rank]
 rw [hv,<- hsum]
 apply Summable.tsum_le_tsum_of_inj (ι:=T) inc hi _ _ Summable.of_finite Summable.of_finite
 . intro q _
   dsimp [W]
   positivity
 . intro u
   change Real.log (absNorm u.val.1.val:ℝ) <=
     ((u.val.1.val.ramificationIdx ℤ*u.val.1.val.inertiaDeg ℤ:ℕ):ℝ)*Real.log p
   rw [<- hpw u,Nat.cast_pow,Real.log_pow]
   have:u.val.1.val.IsPrime:=u.val.1.property.1
   apply mul_le_mul_of_nonneg_right _ hlog
   exact_mod_cast Nat.le_mul_of_pos_left _ (u.val.1.val.ramificationIdx_pos ℤ)
end L0
namespace L0
open Complex Ideal NumberField
lemma qmv (K:Type*) [Field K] [NumberField K] {s:ℂ} (hs:1 < s.re):LSeries (fun n=>(qh K n:ℂ)) s=-logDeriv (dedekindZeta K) s:=by
 let qic (u:q8 K × ℕ):ℂ:=log (absNorm u.1.val:ℂ) *
   (absNorm u.1.val:ℂ)^(-((u.2+1:ℕ):ℂ)*s)
 have hsum:HasSum qic (-logDeriv (dedekindZeta K) s):=by
   rw [D0.qeo K hs]
   exact (D0.qcu K s hs).hasSum
 have group:=hsum.tsum_fiberwise (vd K)
 rw [<- group.tsum_eq]
 apply tsum_congr
 intro n
 have hterm:∀ u:{u:q8 K × ℕ // vd K u=n},
     qic u.val=(Real.log (absNorm u.val.1.val):ℂ)*(n:ℂ)^(-s):=by
   rintro ⟨u,hu⟩
   subst n
   dsimp only [qic,vd]
   rw [Nat.cast_pow,<- natCast_cpow_natCast_mul,ofReal_log (Nat.cast_nonneg _),ofReal_natCast]
   congr 2
   ring
 change LSeries.term _ s n=∑' u:{u:q8 K × ℕ // vd K u=n},qic u.val
 rw [show (fun u:{u:q8 K × ℕ // vd K u=n}=>qic u.val) =
     fun u=>(Real.log (absNorm u.val.1.val):ℂ)*(n:ℂ)^(-s) from funext hterm,
   tsum_mul_right,<- ofReal_tsum]
 by_cases hn:n=0
 . subst n
   simp [LSeries.term,zero_cpow (neg_ne_zero.mpr (ne_zero_of_one_lt_re hs))]
 . simp [LSeries.term,hn,qh,cpow_neg,div_eq_mul_inv]
end L0
end
end
