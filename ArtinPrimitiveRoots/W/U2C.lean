/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Euler product of the Dedekind zeta function:
  ζ_K(s) = ∏_p ∏_{P | p} (1 - p^{-f_P s})⁻¹   (Re s > 1).
Uses Mathlib only. The last lines of the proof of `tendsto_sum_idealCount_div` are those of Mathlib's
proof of `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`
(`Mathlib/NumberTheory/NumberField/DedekindZeta.lean`, Copyright (c) 2025 Xavier Roblot, Apache
License 2.0), which proves the same limit inside a larger statement.
-/
import Mathlib
import ArtinPrimitiveRoots.W.U2B

open Filter Ideal NumberField Asymptotics
open scoped Topology

namespace Artin

noncomputable section

/-! ### Products of geometric series over a finite index type -/

lemma hasSum_fin_prod_geom (n : ℕ) (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ < 1) :
    HasSum (fun k : Fin n → ℕ => ∏ i, y i ^ k i) (∏ i, (1 - y i)⁻¹) ∧
      Summable (fun k : Fin n → ℕ => ‖∏ i, y i ^ k i‖) := by
  induction n with
  | zero =>
    refine ⟨?_, (hasSum_fintype _).summable⟩
    simp
  | succ n ih =>
    have h2 : HasSum (fun k : Fin n → ℕ => ∏ i, y i.succ ^ k i) (∏ i : Fin n, (1 - y i.succ)⁻¹) :=
      (ih (fun i => y i.succ) (fun i => hy i.succ)).1
    have h2n : Summable (fun k : Fin n → ℕ => ‖∏ i, y i.succ ^ k i‖) :=
      (ih (fun i => y i.succ) (fun i => hy i.succ)).2
    have h1 : HasSum (fun j : ℕ => y 0 ^ j) (1 - y 0)⁻¹ := hasSum_geometric_of_norm_lt_one (hy 0)
    have h1n : Summable (fun j : ℕ => ‖y 0 ^ j‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hy 0)
    have hmuln : Summable (fun x : ℕ × (Fin n → ℕ) =>
        ‖y 0 ^ x.1 * ∏ i : Fin n, y i.succ ^ x.2 i‖) :=
      Summable.mul_norm (f := fun j : ℕ => y 0 ^ j)
        (g := fun k : Fin n → ℕ => ∏ i, y i.succ ^ k i) h1n h2n
    have hmul : HasSum (fun x : ℕ × (Fin n → ℕ) => y 0 ^ x.1 * ∏ i : Fin n, y i.succ ^ x.2 i)
        ((1 - y 0)⁻¹ * ∏ i : Fin n, (1 - y i.succ)⁻¹) :=
      HasSum.mul (f := fun j : ℕ => y 0 ^ j) (g := fun k : Fin n → ℕ => ∏ i, y i.succ ^ k i)
        h1 h2 hmuln.of_norm
    set e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    have hfun : (fun k : Fin (n + 1) → ℕ => ∏ i, y i ^ k i) ∘ e =
        fun x : ℕ × (Fin n → ℕ) => y 0 ^ x.1 * ∏ i : Fin n, y i.succ ^ x.2 i := by
      funext x
      simp [e, Fin.consEquiv, Fin.prod_univ_succ]
    constructor
    · rw [← e.hasSum_iff, hfun, Fin.prod_univ_succ]
      exact hmul
    · rw [← e.summable_iff]
      convert hmuln using 2 with x
      exact congrArg norm (congrFun hfun x)

lemma hasSum_fintype_prod_geom {ι : Type*} [Fintype ι] (y : ι → ℂ) (hy : ∀ i, ‖y i‖ < 1) :
    HasSum (fun k : ι → ℕ => ∏ i, y i ^ k i) (∏ i, (1 - y i)⁻¹) := by
  set n := Fintype.card ι
  let σ : ι ≃ Fin n := Fintype.equivFin ι
  have h := (hasSum_fin_prod_geom n (y ∘ σ.symm) (fun i => hy _)).1
  let τ : (ι → ℕ) ≃ (Fin n → ℕ) := σ.arrowCongr (Equiv.refl ℕ)
  rw [← τ.symm.hasSum_iff]
  have hval : ∏ i, (1 - y i)⁻¹ = ∏ i : Fin n, (1 - (y ∘ σ.symm) i)⁻¹ :=
    (Fintype.prod_equiv σ _ _ (fun i => by simp)).trans rfl
  rw [hval]
  convert h using 1
  funext k
  simp only [Function.comp_apply]
  exact Fintype.prod_equiv σ _ _ (fun i => by simp [τ, Equiv.arrowCongr])

/-! ### The local factor -/

variable {K : Type*} [Field K] [NumberField K]

section Local

variable (p : ℕ) [hp : Fact p.Prime]

lemma inertiaDeg_primesOverNat_pos (P : primesOverNat K p) : 0 < P.1.inertiaDeg ℤ :=
  inertiaDeg_pos P.1 ℤ

instance finite_fiber (e : ℕ) :
    Finite {k : primesOverNat K p → ℕ // ∑ P, P.1.inertiaDeg ℤ * k P = e} := by
  refine Finite.of_injective (fun k : {k : primesOverNat K p → ℕ // ∑ P, P.1.inertiaDeg ℤ * k P = e} =>
    fun P => (⟨k.1 P, ?_⟩ : Fin (e + 1))) ?_
  · have h1 : k.1 P ≤ P.1.inertiaDeg ℤ * k.1 P :=
      Nat.le_mul_of_pos_left _ (inertiaDeg_primesOverNat_pos p P)
    have h2 : P.1.inertiaDeg ℤ * k.1 P ≤ e :=
      calc P.1.inertiaDeg ℤ * k.1 P ≤ ∑ Q, Q.1.inertiaDeg ℤ * k.1 Q :=
            Finset.single_le_sum (f := fun Q => Q.1.inertiaDeg ℤ * k.1 Q)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ P)
        _ = e := k.2
    omega
  · intro k k' h
    ext P
    have := congrFun h P
    simpa using this

variable (K) in
/-- The local Euler factor of `ζ_K` at `p` (inverted): `∏_{P | p} (1 - x ^ f_P)`. -/
def localPoly (x : ℂ) : ℂ := ∏ P : primesOverNat K p, (1 - x ^ P.1.inertiaDeg ℤ)

lemma hasSum_local (x : ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun e : ℕ => (idealCount K (p ^ e) : ℂ) * x ^ e) (localPoly K p x)⁻¹ := by
  set w : (primesOverNat K p → ℕ) → ℕ := fun k => ∑ P, P.1.inertiaDeg ℤ * k P with hw
  have hgeom := hasSum_fintype_prod_geom (fun P : primesOverNat K p => x ^ P.1.inertiaDeg ℤ)
    (fun P => by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hx (inertiaDeg_primesOverNat_pos p P).ne')
  have hval : (localPoly K p x)⁻¹ = ∏ P : primesOverNat K p, (1 - x ^ P.1.inertiaDeg ℤ)⁻¹ := by
    simp [localPoly, Finset.prod_inv_distrib]
  rw [hval]
  have hterm : (fun k : primesOverNat K p → ℕ => ∏ P, (x ^ P.1.inertiaDeg ℤ) ^ k P) =
      fun k => x ^ w k := by
    funext k
    simp only [← pow_mul, hw]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  rw [hterm] at hgeom
  let E := Equiv.sigmaFiberEquiv w
  rw [← E.hasSum_iff] at hgeom
  refine hgeom.sigma (fun e => ?_)
  have : Fintype {k : primesOverNat K p → ℕ // w k = e} := Fintype.ofFinite _
  have hc : (fun c : {k : primesOverNat K p → ℕ // w k = e} => ((fun k => x ^ w k) ∘ E) ⟨e, c⟩) =
      fun _ => x ^ e := by
    funext c
    simp [E, Equiv.sigmaFiberEquiv, c.2]
  rw [hc]
  convert hasSum_fintype (fun _ : {k : primesOverNat K p → ℕ // w k = e} => x ^ e) using 1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, idealCount_prime_pow K p e,
    Nat.card_eq_fintype_card]

end Local

/-! ### Convergence of the Dedekind zeta series -/

variable (K) in
lemma tendsto_sum_idealCount_div : ∃ l : ℝ, Tendsto
    (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / (n : ℝ)) atTop (𝓝 l) := by
  refine ⟨_, ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    fun n ↦ ?_⟩
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, idealCount]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp,
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

variable (K) in
/-- The Dirichlet series `∑ a_K(n) n^{-s}` of the ideal counts converges absolutely on `Re s > 1`. -/
lemma idealCount_lseriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => (idealCount K n : ℂ)) s := by
  obtain ⟨l, hl⟩ := tendsto_sum_idealCount_div K
  have := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (idealCount K n : ℝ))
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hl)) (fun n => Nat.cast_nonneg _)
    zero_le_one hs
  simpa using this

lemma natCast_pow_cpow (p e : ℕ) (s : ℂ) : (((p ^ e : ℕ) : ℂ)) ^ s = ((p : ℂ) ^ s) ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

variable (K) in
/-- The twisted arithmetic function `n ↦ a_K(n) n^{-s}`. -/
def zetaTerm (s : ℂ) : ArithmeticFunction ℂ where
  toFun n := LSeries.term (fun n => (idealCount K n : ℂ)) s n
  map_zero' := LSeries.term_zero _ _

lemma zetaTerm_isMultiplicative (s : ℂ) : (zetaTerm K s).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {m n} hm hn hmn => ?_⟩
  · simp [zetaTerm, LSeries.term, idealCount_one]
  · simp only [zetaTerm, ArithmeticFunction.coe_mk, LSeries.term,
      mul_ne_zero hm hn, hm, hn, ite_false, idealCount_mul K (Nat.Coprime.coprime_dvd_left
        dvd_rfl hmn), Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    rw [mul_div_mul_comm]

/-- **Euler product of the Dedekind zeta function.** -/
theorem dedekindZeta_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes =>
      haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
      (localPoly K (p : ℕ) ((p : ℂ) ^ (-s)))⁻¹) (dedekindZeta K s) := by
  have hsum : Summable (fun n => ‖zetaTerm K s n‖) := by
    have := idealCount_lseriesSummable K hs
    exact summable_norm_iff.mpr this
  have h := (zetaTerm_isMultiplicative (K := K) s).eulerProduct_hasProd hsum
  have hz : ∑' n, zetaTerm K s n = dedekindZeta K s := rfl
  rw [hz] at h
  convert h using 2 with p
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hp0 : (p : ℕ) ≠ 0 := p.2.ne_zero
  have hx : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hp0), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  refine (hasSum_local (K := K) (p : ℕ) _ hx).tsum_eq.symm.trans (tsum_congr fun e => ?_)
  simp only [zetaTerm, ArithmeticFunction.coe_mk, LSeries.term,
    pow_ne_zero e hp0, ite_false, natCast_pow_cpow, Complex.cpow_neg, inv_pow, div_eq_mul_inv]

end

end Artin
