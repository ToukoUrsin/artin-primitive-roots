/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.W.SPLIT2A

open Polynomial NumberField
open scoped Pointwise

namespace Artin
namespace SPLIT2

/-- An integer lies in a prime over `(p)` iff `p` divides it. -/
theorem intCast_mem_iff {B : Type*} [CommRing B] (p : ℕ) (P : Ideal B)
    [P.LiesOver (Ideal.span {(p : ℤ)})] (m : ℤ) : (m : B) ∈ P ↔ (p : ℤ) ∣ m := by
  rw [← Ideal.mem_span_singleton, Ideal.over_def P (Ideal.span {(p : ℤ)}), Ideal.mem_under,
    algebraMap_int_eq, eq_intCast]

/-- Congruences mod `p` are congruences mod a prime `P` over `(p)`. -/
theorem zmod_intCast_eq_iff {B : Type*} [CommRing B] (p : ℕ) (P : Ideal B)
    [P.LiesOver (Ideal.span {(p : ℤ)})] (m n : ℤ) :
    (m : ZMod p) = n ↔ Ideal.Quotient.mk P (m : B) = Ideal.Quotient.mk P (n : B) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Ideal.Quotient.eq, ← Int.cast_sub, intCast_mem_iff p P,
    dvd_sub_comm]

theorem isIntegral_of_pow_eq {K : Type*} [Field K] {k : ℕ} (hk : k ≠ 0) {a : ℤ} {x : K}
    (hx : x ^ k = (a : K)) : IsIntegral ℤ x :=
  ⟨X ^ k - C a, monic_X_pow_sub_C a hk, by rw [eval₂_sub, eval₂_X_pow, eval₂_C, hx]; simp⟩

theorem mem_rootSet_X_pow_sub_C {K : Type*} [Field K] [Algebra ℚ K] {k : ℕ} (hk : k ≠ 0)
    {a : ℤ} (x : K) : x ∈ (X ^ k - C (a : ℚ)).rootSet K ↔ x ^ k = (a : K) := by
  rw [mem_rootSet, and_iff_right (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hk) _)]
  simp [sub_eq_zero]

theorem pow_eq_of_coe {K : Type*} [Field K] [NumberField K] {k : ℕ} {a : ℤ} (y : 𝓞 K)
    (hy : (y : K) ^ k = (a : K)) : y ^ k = (a : 𝓞 K) := by
  ext
  simpa using hy

theorem coe_smul_ringOfIntegers {K : Type*} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (y : 𝓞 K) : ((σ • y : 𝓞 K) : K) = σ (y : K) := rfl

theorem smul_natCast_ringOfIntegers {K : Type*} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (n : ℕ) : σ • (n : 𝓞 K) = n := by
  ext
  rw [coe_smul_ringOfIntegers]
  simp

theorem kummerSplitting_aux (a : ℤ) (k p : ℕ) (ha : a ≠ 0) (hk : k ≠ 0) (hp : p.Prime)
    (hpka : ¬ (p : ℤ) ∣ k * a) :
    SplitsCompletely (KummerField a k) p ↔ k ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / k) = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hsep : (X ^ k - C (a : ℚ)).Separable :=
    separable_X_pow_sub_C _ (by exact_mod_cast hk) (by exact_mod_cast ha)
  have : IsGalois ℚ (KummerField a k) := IsGalois.of_separable_splitting_field hsep
  obtain ⟨⟨P, hPprime, hPover⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver
    (S := 𝓞 (KummerField a k))
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(p : ℤ)})
  have hpos : 0 < Module.finrank ℚ (KummerField a k) := Module.finrank_pos
  -- orbit–stabilizer
  have hcount : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KummerField a k))).ncard *
      Nat.card (MulAction.stabilizer (KummerField a k ≃ₐ[ℚ] KummerField a k) P) =
      Module.finrank ℚ (KummerField a k) := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 (KummerField a k))
      (KummerField a k ≃ₐ[ℚ] KummerField a k) (Ideal.span {(p : ℤ)}) P,
      ← IsGaloisGroup.card_eq_finrank (KummerField a k ≃ₐ[ℚ] KummerField a k) ℚ (KummerField a k)]
    simpa using Nat.card_congr
      (MulAction.orbitProdStabilizerEquivGroup (KummerField a k ≃ₐ[ℚ] KummerField a k) P)
  -- `k a` is a unit mod `P`
  have hka : (k : 𝓞 (KummerField a k)) * (a : 𝓞 (KummerField a k)) ∉ P := by
    intro h
    apply hpka
    rw [← intCast_mem_iff p P]
    push_cast
    exact h
  -- roots of `X^k - a` as algebraic integers
  have hroot : ∀ x ∈ (X ^ k - C (a : ℚ)).rootSet (KummerField a k),
      ∃ y : 𝓞 (KummerField a k), (y : KummerField a k) = x ∧ y ^ k = (a : 𝓞 (KummerField a k)) := by
    intro x hx
    have hxk := (mem_rootSet_X_pow_sub_C hk x).mp hx
    exact ⟨⟨x, (mem_integralClosure_iff ℤ _).mpr (isIntegral_of_pow_eq hk hxk)⟩, rfl,
      pow_eq_of_coe _ hxk⟩
  constructor
  · -- split completely ⇒ residue degree 1 ⇒ `k` distinct roots of `X^k - a` in `𝔽_p`
    intro hs
    have hef := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (Ideal.span {(p : ℤ)}) (𝓞 (KummerField a k)) (KummerField a k ≃ₐ[ℚ] KummerField a k)
    rw [IsGaloisGroup.card_eq_finrank (KummerField a k ≃ₐ[ℚ] KummerField a k) ℚ (KummerField a k)]
      at hef
    have hs' : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KummerField a k))).ncard =
      Module.finrank ℚ (KummerField a k) := hs
    rw [hs'] at hef
    have hf1 := Nat.dvd_one.mp (Dvd.intro_left _ (Nat.eq_of_mul_eq_mul_left hpos (hef.trans (mul_one _).symm)))
    rw [Ideal.inertiaDegIn_eq_inertiaDeg _ P (KummerField a k ≃ₐ[ℚ] KummerField a k)] at hf1
    have hcardP : Nat.card (𝓞 (KummerField a k) ⧸ P) = p := by
      have := Ideal.pow_inertiaDeg p P
      rw [hf1, pow_one, Ideal.absNorm_apply, Submodule.cardQuot_apply] at this
      exact this.symm
    have : Finite (𝓞 (KummerField a k) ⧸ P) :=
      Nat.finite_of_card_ne_zero (by rw [hcardP]; exact hp.ne_zero)
    letI := Ideal.Quotient.field P
    have hane : ((a : 𝓞 (KummerField a k) ⧸ P)) ≠ 0 := by
      intro h
      rw [← map_intCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem,
        intCast_mem_iff p P] at h
      exact hpka (dvd_mul_of_dvd_right h _)
    have hcardroots : Fintype.card ((X ^ k - C (a : ℚ)).rootSet (KummerField a k)) = k := by
      rw [card_rootSet_eq_natDegree hsep (SplittingField.splits _), natDegree_X_pow_sub_C]
    let r : (X ^ k - C (a : ℚ)).rootSet (KummerField a k) → 𝓞 (KummerField a k) ⧸ P :=
      fun x => Ideal.Quotient.mk P (hroot x.1 x.2).choose
    have hr : Function.Injective r := by
      intro x x' hxx
      by_contra hne
      have h1 := (hroot x.1 x.2).choose_spec
      have h2 := (hroot x'.1 x'.2).choose_spec
      have hne' : (hroot x.1 x.2).choose ≠ (hroot x'.1 x'.2).choose := by
        intro h
        apply hne
        apply Subtype.ext
        rw [← h1.1, ← h2.1, h]
      exact sub_notMem_of_pow_eq P h1.2 h2.2 hne' hka (Ideal.Quotient.eq.mp hxx)
    have hroots : ∀ z ∈ Finset.univ.image r, z ^ k = ((a : 𝓞 (KummerField a k) ⧸ P)) := by
      intro z hz
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      simp only [r]
      rw [← map_pow, (hroot x.1 x.2).choose_spec.2]
      exact map_intCast _ _
    obtain ⟨hdvd, hpw⟩ := dvd_and_pow_eq_one_of_roots hk hane (Finset.univ.image r)
      (by rw [Finset.card_image_of_injective _ hr, Finset.card_univ, hcardroots]) hroots
    rw [hcardP] at hdvd hpw
    refine ⟨hdvd, ?_⟩
    have := (zmod_intCast_eq_iff p P (a ^ ((p - 1) / k)) 1).mpr (by simpa using hpw)
    simpa using this
  · -- the criterion ⇒ the decomposition group is trivial
    rintro ⟨hdvd, hpow⟩
    rw [SplitsCompletely, ← hcount]
    suffices hbot : MulAction.stabilizer (KummerField a k ≃ₐ[ℚ] KummerField a k) P = ⊥ by
      rw [hbot, Subgroup.card_bot, mul_one]
    letI := Ideal.Quotient.field P
    have : CharP (𝓞 (KummerField a k) ⧸ P) p := by
      refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
      rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
      have := (intCast_mem_iff p P (p : ℤ)).mpr dvd_rfl
      rwa [Int.cast_natCast] at this
    have hamod : (Ideal.Quotient.mk P (a : 𝓞 (KummerField a k))) ^ ((p - 1) / k) = 1 := by
      have := (zmod_intCast_eq_iff p P (a ^ ((p - 1) / k)) 1).mp (by push_cast; exact hpow)
      simpa using this
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff] at hσ
    have hfix : ∀ x ∈ (X ^ k - C (a : ℚ)).rootSet (KummerField a k), σ x = x := by
      intro x hx
      obtain ⟨y, hyx, hyk⟩ := hroot x hx
      have hσyk : (σ • y) ^ k = (a : 𝓞 (KummerField a k)) := by
        apply pow_eq_of_coe
        rw [coe_smul_ringOfIntegers, ← map_pow, hyx, (mem_rootSet_X_pow_sub_C hk x).mp hx,
          map_intCast]
      have h1 : (Ideal.Quotient.mk P y) ^ (p - 1) = 1 := by
        rw [← Nat.mul_div_cancel' hdvd, pow_mul, ← map_pow, hyk]
        exact hamod
      have hres : (Ideal.Quotient.mk P y) ^ p = Ideal.Quotient.mk P y := by
        rw [← Nat.sub_add_cancel hp.one_lt.le, pow_succ, h1, one_mul]
      obtain ⟨n, hn⟩ := exists_natCast_eq_of_pow_eq_self p (Ideal.Quotient.mk P y) hres
      have hyn : y - (n : 𝓞 (KummerField a k)) ∈ P := by
        rw [← Ideal.Quotient.eq, map_natCast, hn]
      have hσyn : σ • y - (n : 𝓞 (KummerField a k)) ∈ P := by
        have := Ideal.smul_mem_pointwise_smul σ _ P hyn
        rwa [hσ, smul_sub, smul_natCast_ringOfIntegers] at this
      have hdiff : σ • y - y ∈ P := by
        have := sub_mem hσyn hyn
        rwa [sub_sub_sub_cancel_right] at this
      have heq : σ • y = y := by
        by_contra hne
        exact sub_notMem_of_pow_eq P hσyk hyk hne hka hdiff
      rw [← hyx, ← coe_smul_ringOfIntegers, heq]
    apply AlgEquiv.coe_toAlgHom_injective
    refine AlgHom.ext_of_adjoin_eq_top
      (Polynomial.IsSplittingField.adjoin_rootSet (KummerField a k) (X ^ k - C (a : ℚ))) ?_
    intro x hx
    simpa using hfix x hx

end SPLIT2

theorem kummerSplitting : KummerSplitting := fun a k p ha hk hp hpka =>
  SPLIT2.kummerSplitting_aux a k p ha hk hp hpka

end Artin

#print axioms Artin.kummerSplitting
