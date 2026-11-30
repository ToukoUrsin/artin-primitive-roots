/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

/-! Generic lemmas for `Artin.kummerDegreeAssembly`. -/

open Polynomial

namespace Artin
namespace DEGASM

/-- A rational `q`-th root of an integer is an integer. -/
theorem rat_pow_eq_int {q : ℕ} (hq : q ≠ 0) {y : ℚ} {b : ℤ} (h : y ^ q = b) :
    ∃ n : ℤ, b = n ^ q := by
  have hden : y.den ^ q = 1 := by
    have := congrArg Rat.den h
    rwa [Rat.den_pow, Rat.den_intCast] at this
  have h1 : y.den = 1 := (Nat.pow_eq_one.mp hden).resolve_right hq
  refine ⟨y.num, ?_⟩
  have hy : (y.num : ℚ) = y := Rat.intCast_num_of_den_eq_one h1
  exact_mod_cast (show (b : ℚ) = (y.num : ℚ) ^ q by rw [hy, h])

theorem isIntegral_of_pow_eq {K E : Type*} [Field K] [CommRing E] [Algebra K E] {n : ℕ}
    (hn : n ≠ 0) {a : K} {γ : E} (h : γ ^ n = algebraMap K E a) : IsIntegral K γ :=
  ⟨X ^ n - C a, monic_X_pow_sub_C a hn, by rw [← aeval_def]; simp [h]⟩

theorem natDegree_minpoly_eq {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ} {a : K}
    (hirr : Irreducible (X ^ n - C a)) {γ : E} (hγ : γ ^ n = algebraMap K E a) :
    (minpoly K γ).natDegree = n := by
  have hn : n ≠ 0 := ne_zero_of_irreducible_X_pow_sub_C hirr
  have hmon : (X ^ n - C a).Monic := monic_X_pow_sub_C a hn
  rw [← minpoly.eq_of_irreducible_of_monic hirr (by simp [hγ]) hmon, natDegree_X_pow_sub_C]

theorem natDegree_minpoly_two_mul {K E : Type*} [Field K] [Field E] [Algebra K E] {m : ℕ}
    (hm : Odd m) {a : K} (ha : ∀ p : ℕ, p.Prime → p ∣ m → ∀ y : K, y ^ p ≠ a)
    (h2 : ∀ y : K, y ^ 2 ≠ a) {γ : E} (hγ : γ ^ (2 * m) = algebraMap K E a) :
    (minpoly K γ).natDegree = 2 * m := by
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm).elim
  have hn0 : 2 * m ≠ 0 := by omega
  have hint : IsIntegral K γ := isIntegral_of_pow_eq hn0 hγ
  have : FiniteDimensional K (IntermediateField.adjoin K {γ}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hfin : Module.finrank K (IntermediateField.adjoin K {γ}) = (minpoly K γ).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hγF : γ ∈ IntermediateField.adjoin K {γ} := IntermediateField.mem_adjoin_simple_self K γ
  let γ2 : IntermediateField.adjoin K {γ} := ⟨γ ^ 2, pow_mem hγF 2⟩
  let γm : IntermediateField.adjoin K {γ} := ⟨γ ^ m, pow_mem hγF m⟩
  have e2 : γ2 ^ m = algebraMap K _ a := by
    apply Subtype.ext
    simp only [γ2, SubmonoidClass.coe_pow]
    rw [← pow_mul, hγ]; rfl
  have em : γm ^ 2 = algebraMap K _ a := by
    apply Subtype.ext
    simp only [γm, SubmonoidClass.coe_pow]
    rw [← pow_mul, mul_comm, hγ]; rfl
  have d1 : m ∣ Module.finrank K (IntermediateField.adjoin K {γ}) := by
    have := minpoly.degree_dvd (IsIntegral.of_finite K γ2)
    rwa [natDegree_minpoly_eq (irreducible_X_pow_sub_C_of_odd hm ha) e2] at this
  have d2 : 2 ∣ Module.finrank K (IntermediateField.adjoin K {γ}) := by
    have := minpoly.degree_dvd (IsIntegral.of_finite K γm)
    rwa [natDegree_minpoly_eq (irreducible_X_pow_sub_C_of_prime Nat.prime_two h2) em] at this
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have d : 2 * m ∣ (minpoly K γ).natDegree := hfin ▸ hcop.mul_dvd_of_dvd_of_dvd d2 d1
  have le : (minpoly K γ).natDegree ≤ 2 * m := by
    have hdvd := minpoly.dvd K γ (show aeval γ (X ^ (2 * m) - C a) = 0 by simp [hγ])
    have := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero (by omega) a)
    rwa [natDegree_X_pow_sub_C] at this
  exact le_antisymm le (Nat.le_of_dvd (minpoly.natDegree_pos hint) d)

theorem natDegree_minpoly_sq {K E : Type*} [Field K] [Field E] [Algebra K E] {m : ℕ}
    (hm : Odd m) {δ : K} (ha : ∀ p : ℕ, p.Prime → p ∣ m → ∀ y : K, y ^ p ≠ δ ^ 2)
    {γ : E} (hγ : γ ^ (2 * m) = algebraMap K E (δ ^ 2)) :
    (minpoly K γ).natDegree = m := by
  have h' : (γ ^ m) ^ 2 = (algebraMap K E δ) ^ 2 := by rw [← pow_mul, mul_comm, hγ, map_pow]
  obtain ⟨ε, hε, hεγ⟩ : ∃ ε : K, ε ^ 2 = 1 ∧ γ ^ m = algebraMap K E (ε * δ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h]⟩
  apply natDegree_minpoly_eq (irreducible_X_pow_sub_C_of_odd hm ?_) hεγ
  intro p hp hpm y hy
  exact ha p hp hpm (y ^ 2) (by rw [← pow_mul, mul_comm, pow_mul, hy, mul_pow, hε, one_mul])

/-- A field in which `X ^ k - C a` (`a ≠ 0`, characteristic zero) splits contains a primitive
`k`-th root of unity. -/
theorem exists_isPrimitiveRoot_of_splits {L : Type*} [Field L] [CharZero L] {k : ℕ} (hk : k ≠ 0)
    {a : L} (ha : a ≠ 0) (hs : Splits (X ^ k - C a)) : ∃ ζ : L, IsPrimitiveRoot ζ k := by
  let Ω := AlgebraicClosure L
  let i : L →+* Ω := algebraMap L Ω
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : NeZero (k : Ω) := ⟨by exact_mod_cast hk⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic k Ω)
    (degree_cyclotomic_pos k Ω (Nat.pos_of_ne_zero hk)).ne'
  have hzp : IsPrimitiveRoot z k := isRoot_cyclotomic_iff.mp hz
  obtain ⟨β, hβ⟩ := hs.exists_eval_eq_zero (by
    rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hk)]; exact_mod_cast hk)
  have hβk : β ^ k = a := by simpa [sub_eq_zero] using hβ
  have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_pow hk] at hβk; exact ha hβk.symm
  have hroot : z * i β ∈ ((X ^ k - C a).map i).roots := by
    rw [mem_roots (map_ne_zero (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hk) a))]
    simp [IsRoot, mul_pow, hzp.pow_eq_one, ← map_pow, hβk]
  rw [hs.roots_map i] at hroot
  obtain ⟨α, -, hαe⟩ := Multiset.mem_map.mp hroot
  refine ⟨α / β, ?_⟩
  have hiβ : i β ≠ 0 := (map_ne_zero i).mpr hβ0
  have : i (α / β) = z := by rw [map_div₀, hαe, mul_div_assoc, div_self hiβ, mul_one]
  exact (IsPrimitiveRoot.map_iff_of_injective i.injective).mp (this ▸ hzp)

end DEGASM
end Artin
