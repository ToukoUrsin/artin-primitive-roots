/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

namespace Artin

open Polynomial IntermediateField

theorem notPowInCyclotomic : NotPowInCyclotomic := by
  intro q n hq hq2 hn K _ _ _ x hx hex
  obtain ⟨β, hβ⟩ := hex
  have : Fact q.Prime := ⟨hq⟩
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hirr : Irreducible (X ^ q - C x) :=
    irreducible_X_pow_sub_C_of_prime hq (fun b hb => hx ⟨b, hb⟩)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ⟨0, by simp [hq.ne_zero]⟩
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {n} ℚ K
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {n} ℚ K
  have hβint : IsIntegral ℚ β := IsIntegral.of_finite ℚ β
  have hmin : minpoly ℚ β = X ^ q - C x :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hβ])
      (monic_X_pow_sub_C _ hq.ne_zero)).symm
  set L := ℚ⟮β⟯ with hL
  have : FiniteDimensional ℚ L := adjoin.finiteDimensional hβint
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hdeg : Module.finrank ℚ L = q := by
    rw [adjoin.finrank hβint, hmin, natDegree_X_pow_sub_C]
  have : IsGalois ℚ L := inferInstance
  have hcard : Nat.card Gal(L/ℚ) = q := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have : Nontrivial Gal(L/ℚ) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    omega
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(L/ℚ))
  set γ : L := AdjoinSimple.gen ℚ β with hγdef
  have hγq : γ ^ q = algebraMap ℚ L x := by
    apply Subtype.ext
    simp [hγdef, hβ]
  have hγ0 : γ ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne_zero] at hγq
    exact hx0 ((algebraMap ℚ L).injective (by rw [← hγq, map_zero]))
  have hσγ : σ γ ≠ γ := by
    intro h
    apply hσ
    have : σ.toAlgHom = (1 : Gal(L/ℚ)).toAlgHom := by
      apply adjoin_algHom_ext
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact h
    exact AlgEquiv.coe_toAlgHom_injective this
  set ζ : L := σ γ / γ with hζdef
  have hζq : ζ ^ q = 1 := by
    rw [hζdef, div_pow, ← map_pow, hγq, AlgEquiv.commutes, div_self]
    rw [← hγq]
    exact pow_ne_zero _ hγ0
  have hζ1 : ζ ≠ 1 := by
    rw [hζdef, Ne, div_eq_one_iff_eq hγ0]
    exact hσγ
  have hprim : IsPrimitiveRoot ζ q := orderOf_eq_prime hζq hζ1 ▸ IsPrimitiveRoot.orderOf ζ
  have hdvd := minpoly.degree_dvd (IsIntegral.of_finite ℚ ζ) (L := L)
  rw [← cyclotomic_eq_minpoly_rat hprim hq.pos, natDegree_cyclotomic, Nat.totient_prime hq,
    hdeg] at hdvd
  have h1 : q - 1 ∣ 1 := by
    have := Nat.dvd_sub hdvd (dvd_refl (q - 1))
    rwa [show q - (q - 1) = 1 by omega] at this
  have := Nat.le_of_dvd one_pos h1
  omega

end Artin

#print axioms Artin.notPowInCyclotomic
