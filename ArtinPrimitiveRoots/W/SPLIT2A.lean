/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib

open Polynomial

namespace Artin
namespace SPLIT2

/-- Distinct roots of `X^k - c` stay distinct modulo a prime ideal not containing `k c`. -/
theorem sub_notMem_of_pow_eq {B : Type*} [CommRing B] [IsDomain B] (P : Ideal B) [P.IsPrime]
    {k : ℕ} {x y c : B} (hx : x ^ k = c) (hy : y ^ k = c) (hxy : x ≠ y)
    (hc : (k : B) * c ∉ P) : x - y ∉ P := by
  intro hmem
  obtain _ | n := k
  · simp at hc
  have hsum : ∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n + 1 - 1 - i) = 0 := by
    have h := geom_sum₂_mul x y (n + 1)
    rw [hx, hy, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hxy)
  have hq : Ideal.Quotient.mk P x = Ideal.Quotient.mk P y := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
  have h2 := congrArg (Ideal.Quotient.mk P) hsum
  simp only [map_sum, map_mul, map_pow, map_zero, hq] at h2
  have h3 : ∑ i ∈ Finset.range (n + 1),
      (Ideal.Quotient.mk P y) ^ i * (Ideal.Quotient.mk P y) ^ (n + 1 - 1 - i)
      = ∑ i ∈ Finset.range (n + 1), (Ideal.Quotient.mk P y) ^ n := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← pow_add]; congr 1; simp only [Finset.mem_range] at hi; omega
  rw [h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  apply hc
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hy, map_mul, map_pow, map_natCast, pow_succ,
    ← mul_assoc, h2, zero_mul]

/-- If `X^k - c` has at least `k` roots in a finite field `F`, then `k ∣ |F| - 1` and
`c^((|F|-1)/k) = 1`. -/
theorem dvd_and_pow_eq_one_of_roots {F : Type*} [Field F] [Finite F] {k : ℕ} (hk : k ≠ 0)
    {c : F} (hc : c ≠ 0) (s : Finset F) (hs : k ≤ s.card) (hroot : ∀ x ∈ s, x ^ k = c) :
    k ∣ Nat.card F - 1 ∧ c ^ ((Nat.card F - 1) / k) = 1 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : NeZero k := ⟨hk⟩
  obtain ⟨x0, hx0⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  have hne : ∀ x ∈ s, x ≠ 0 := by
    intro x hx h0
    have := hroot x hx
    rw [h0, zero_pow hk] at this
    exact hc this.symm
  let f : s → rootsOfUnity k F := fun x =>
    ⟨Units.mk0 (x.1 / x0) (div_ne_zero (hne x.1 x.2) (hne x0 hx0)), by
      rw [mem_rootsOfUnity]; ext; simp [div_pow, hroot x.1 x.2, hroot x0 hx0, hc]⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have := congrArg (fun u : rootsOfUnity k F => ((u : Fˣ) : F)) hxy
    simp only [f, Units.val_mk0] at this
    exact Subtype.ext ((div_left_inj₀ (hne x0 hx0)).mp this)
  have h1 : k ≤ Nat.card (rootsOfUnity k F) := by
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_eq_finsetCard] at this
    omega
  have h2 : Nat.card (rootsOfUnity k F) = k := le_antisymm (by apply card_rootsOfUnity) h1
  have hdvd : k ∣ Nat.card F - 1 := by
    rw [← h2, ← Nat.card_units]
    exact Subgroup.card_subgroup_dvd_card _
  refine ⟨hdvd, ?_⟩
  rw [← hroot x0 hx0, ← pow_mul, Nat.mul_div_cancel' hdvd, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one x0 (hne x0 hx0)

/-- In a field of characteristic `p`, a solution of `x^p = x` is (the image of) a natural number. -/
theorem exists_natCast_eq_of_pow_eq_self {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime]
    [CharP F p] (x : F) (hx : x ^ p = x) : ∃ n : ℕ, (n : F) = x := by
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    simpa [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hdeg : (X ^ p - X : (ZMod p)[X]).natDegree = p := natDegree_X_pow_sub_X hp.out.one_lt
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]; exact_mod_cast hp.out.one_lt
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    (by rw [hroots, hdeg, Finset.card_val, Finset.card_univ, ZMod.card])
  have h := congrArg (Polynomial.eval₂ (ZMod.castHom (dvd_refl p) F) x) hprod
  rw [eval₂_multiset_prod, Multiset.map_map] at h
  simp only [Function.comp_def, eval₂_sub, eval₂_X, eval₂_C, eval₂_X_pow, hx, sub_self] at h
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
  obtain ⟨c, -, hc⟩ := h
  refine ⟨c.val, ?_⟩
  rw [ZMod.natCast_val]
  exact ((sub_eq_zero.mp hc).trans (ZMod.castHom_apply c)).symm

end SPLIT2
end Artin
