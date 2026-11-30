/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Abelian factorisation of ζ_K. If outside a finite set of primes the local Euler factor
`∏_{P | p} (1 - x ^ f_P)` equals `∏_{i ∈ T} (1 - χ_i(p) x)`, then
ζ_K(s) = ∏_{i ∈ T} L(s, χ_i) · E(s) with E holomorphic and zero-free on Re s > 0
(no information about the bad primes is needed).
-/
import Mathlib
import ArtinPrimitiveRoots.W.U2A
import ArtinPrimitiveRoots.W.U2C

open Filter Ideal NumberField ArtinPrimitiveRootsConjecture

namespace Artin

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- `∏_{P | p} (1 - x ^ f_P)`, indexed by `p : Nat.Primes`. -/
def lpoly (p : Nat.Primes) (x : ℂ) : ℂ :=
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  localPoly K (p : ℕ) x

lemma localPoly_ne_zero (p : ℕ) [Fact p.Prime] {x : ℂ} (hx : ‖x‖ < 1) : localPoly K p x ≠ 0 := by
  rw [localPoly, Finset.prod_ne_zero_iff]
  intro P _
  rw [sub_ne_zero]
  intro h
  have h' : ‖x ^ P.1.inertiaDeg ℤ‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (inertiaDeg_primesOverNat_pos p P).ne'
  rw [← h, norm_one] at h'
  exact lt_irrefl _ h'

lemma differentiable_localPoly (p : ℕ) [Fact p.Prime] : Differentiable ℂ (localPoly K p) := by
  have : localPoly K p = fun x => ∏ P ∈ (Finset.univ : Finset (primesOverNat K p)),
      (1 - x ^ P.1.inertiaDeg ℤ) := rfl
  rw [this]
  exact Differentiable.fun_finsetProd
    (f := fun (P : primesOverNat K p) (x : ℂ) => 1 - x ^ P.1.inertiaDeg ℤ)
    fun P _ => (differentiable_const _).sub (differentiable_id.pow _)

lemma lpoly_ne_zero (p : Nat.Primes) {x : ℂ} (hx : ‖x‖ < 1) : lpoly K p x ≠ 0 := by
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  exact localPoly_ne_zero (p : ℕ) hx

lemma differentiable_lpoly (p : Nat.Primes) : Differentiable ℂ (lpoly K p) := by
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  exact differentiable_localPoly (p : ℕ)

lemma norm_natPrime_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

lemma one_sub_char_mul_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N) (a : ZMod N) {x : ℂ}
    (hx : ‖x‖ < 1) : 1 - χ a * x ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have : ‖χ a * x‖ < 1 := by
    rw [norm_mul]
    calc ‖χ a‖ * ‖x‖ ≤ 1 * ‖x‖ := by
          gcongr
          exact DirichletCharacter.norm_le_one χ _
      _ < 1 := by rwa [one_mul]
  rw [← h, norm_one] at this
  exact lt_irrefl _ this

lemma differentiableAt_cpow_neg (p : Nat.Primes) (s : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ => ((p : ℕ) : ℂ) ^ (-s)) s :=
  DifferentiableAt.const_cpow (f := fun s : ℂ => -s) differentiableAt_id.neg
    (Or.inl (by exact_mod_cast p.2.ne_zero))

/-- **Abelian factorisation of the Dedekind zeta function.** -/
theorem dedekindZeta_eq_prod_LFunction_mul (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (T : Finset ι) (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i)) (S : Finset Nat.Primes)
    (hloc : ∀ p : Nat.Primes, p ∉ S → ∀ x : ℂ, ‖x‖ < 1 →
      lpoly K p x = ∏ i ∈ T, (1 - χ i ((p : ℕ) : ZMod (N i)) * x)) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {s | 0 < s.re} ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta K s =
        (∏ i ∈ T, DirichletCharacter.LFunction (χ i) s) * E s := by
  set g : Nat.Primes → ℂ → ℂ := fun p s =>
    (∏ i ∈ T, (1 - χ i ((p : ℕ) : ZMod (N i)) * ((p : ℕ) : ℂ) ^ (-s))) *
      (lpoly K p (((p : ℕ) : ℂ) ^ (-s)))⁻¹ with hg
  refine ⟨fun s => ∏ p ∈ S, g p s, ?_, ?_, ?_⟩
  · intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_finsetProd (f := g) fun p _ => ?_
    have hc := differentiableAt_cpow_neg p s
    have h1 : DifferentiableAt ℂ (fun s : ℂ =>
        ∏ i ∈ T, (1 - χ i ((p : ℕ) : ZMod (N i)) * ((p : ℕ) : ℂ) ^ (-s))) s :=
      DifferentiableAt.fun_finsetProd
        (f := fun i s => 1 - χ i ((p : ℕ) : ZMod (N i)) * ((p : ℕ) : ℂ) ^ (-s))
        fun i _ => (differentiableAt_const _).sub ((differentiableAt_const _).mul hc)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => lpoly K p (((p : ℕ) : ℂ) ^ (-s))) s :=
      (differentiable_lpoly p).differentiableAt.comp s hc
    exact h1.mul (h2.inv (lpoly_ne_zero p (norm_natPrime_cpow_neg_lt_one p.2 hs)))
  · intro s hs
    rw [Finset.prod_ne_zero_iff]
    intro p _
    have hx := norm_natPrime_cpow_neg_lt_one p.2 hs
    refine mul_ne_zero ?_ (inv_ne_zero (lpoly_ne_zero p hx))
    rw [Finset.prod_ne_zero_iff]
    exact fun i _ => one_sub_char_mul_ne_zero (χ i) _ hx
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    have hx : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 :=
      fun p => norm_natPrime_cpow_neg_lt_one p.2 hs0
    have hZ : HasProd (fun p : Nat.Primes => (lpoly K p (((p : ℕ) : ℂ) ^ (-s)))⁻¹)
        (dedekindZeta K s) := dedekindZeta_hasProd (K := K) hs
    have hL : HasProd (fun p : Nat.Primes =>
        ∏ i ∈ T, (1 - χ i ((p : ℕ) : ZMod (N i)) * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
        (∏ i ∈ T, DirichletCharacter.LFunction (χ i) s) := by
      refine hasProd_prod fun i _ => ?_
      rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
      exact DirichletCharacter.LSeries_eulerProduct_hasProd (χ i) hs
    have hE : HasProd (fun p : Nat.Primes => g p s) (∏ p ∈ S, g p s) := by
      refine hasProd_prod_of_ne_finset_one fun p hp => ?_
      simp only [hg]
      rw [hloc p hp _ (hx p)]
      exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr
        fun i _ => one_sub_char_mul_ne_zero (χ i) _ (hx p))
    have h := hL.mul hE
    have key : (fun p : Nat.Primes =>
        (∏ i ∈ T, (1 - χ i ((p : ℕ) : ZMod (N i)) * ((p : ℕ) : ℂ) ^ (-s))⁻¹) * g p s) =
        fun p => (lpoly K p (((p : ℕ) : ℂ) ^ (-s)))⁻¹ := by
      funext p
      simp only [hg]
      rw [Finset.prod_inv_distrib, ← mul_assoc, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr
        fun i _ => one_sub_char_mul_ne_zero (χ i) _ (hx p)), one_mul]
    rw [key] at h
    exact hZ.unique h

/-- **Half-plane non-vanishing of ζ_K from the assumed statement on Dirichlet L-functions**:
a local factorisation outside a finite set of primes suffices. -/
theorem dedekindZeta_ne_zero_of_local (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (T : Finset ι) (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i)) (S : Finset Nat.Primes)
    (hloc : ∀ p : Nat.Primes, p ∉ S → ∀ x : ℂ, ‖x‖ < 1 →
      lpoly K p x = ∏ i ∈ T, (1 - χ i ((p : ℕ) : ZMod (N i)) * x))
    (Z : ℂ → ℂ) (hZ : IsDedekindZeta K Z) (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Z s ≠ 0 := by
  obtain ⟨E, hE, hE0, hfac⟩ := dedekindZeta_eq_prod_LFunction_mul K T N χ S hloc
  exact dedekindZeta_ne_zero_of_eq_prod K T N χ E hE hE0 hfac Z hZ s hs hs1

/-- Variant: the bad primes are those dividing `D ≠ 0`. -/
theorem dedekindZeta_ne_zero_of_local_of_dvd (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (T : Finset ι) (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i)) (D : ℕ) (hD : D ≠ 0)
    (hloc : ∀ p : ℕ, (hp : p.Prime) → ¬ p ∣ D → ∀ x : ℂ, ‖x‖ < 1 →
      lpoly K ⟨p, hp⟩ x = ∏ i ∈ T, (1 - χ i (p : ZMod (N i)) * x))
    (Z : ℂ → ℂ) (hZ : IsDedekindZeta K Z) (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Z s ≠ 0 :=
  dedekindZeta_ne_zero_of_local K T N χ
    (D.divisors.preimage (fun p : Nat.Primes => (p : ℕ)) Nat.Primes.coe_nat_injective.injOn)
    (fun p hp x hx => hloc p p.2 (fun hd => hp
      (Finset.mem_preimage.mpr (Nat.mem_divisors.mpr ⟨hd, hD⟩))) x hx) Z hZ s hs hs1

end

end Artin
