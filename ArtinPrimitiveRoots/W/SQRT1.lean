/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.W.SQRT1A

/-!
# SQRT1: sqrt s in Q(zeta_k), k squarefree  <=>  s = 1 mod 4 and s | k

(<=) quadratic Gauss sums (file SQRT1A).
(=>) Galois/character count: y with y^2 = s gives a character Gal(K/Q) -> {±1}; the 2^t products
prod_{p in T} p* (T subset of the odd primes of k) give 2^t distinct characters, and
#Hom((Z/k)^x, {±1}) <= 2^t by CRT; so the character of sqrt s is that of some sqrt(d_T), hence s = d_T.
-/

namespace Artin
namespace SQRT1

open Finset

section sgn
variable {K : Type*} [Field K] [CharZero K]

open scoped Classical in
/-- The sign by which σ acts on y. -/
noncomputable def sgn (y : K) (σ : K ≃ₐ[ℚ] K) : ℤˣ := if σ y = y then 1 else -1

lemma sgn_spec {y : K} {z : ℤ} (hz : y ^ 2 = (z : K)) (σ : K ≃ₐ[ℚ] K) :
    σ y = ((sgn y σ : ℤ) : K) * y := by
  unfold sgn
  split_ifs with h
  · simp [h]
  · have h2 : σ y ^ 2 = y ^ 2 := by rw [← map_pow, hz, map_intCast]
    have : (σ y - y) * (σ y + y) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (sub_eq_zero.mp h') h
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linear_combination h'

lemma sgn_unique {y : K} (hy : y ≠ 0) {z : ℤ} (hz : y ^ 2 = (z : K)) (σ : K ≃ₐ[ℚ] K) (u : ℤˣ)
    (h : σ y = ((u : ℤ) : K) * y) : sgn y σ = u := by
  have h1 := sgn_spec hz σ
  rw [h] at h1
  have h2 : ((u : ℤ) : K) = ((sgn y σ : ℤ) : K) := mul_right_cancel₀ hy h1
  exact (Units.ext (Int.cast_injective h2)).symm

/-- The quadratic character attached to a square root of an integer. -/
noncomputable def sgnHom (y : K) (hy : y ≠ 0) (z : ℤ) (hz : y ^ 2 = (z : K)) :
    (K ≃ₐ[ℚ] K) →* ℤˣ where
  toFun := sgn y
  map_one' := sgn_unique hy hz 1 1 (by simp)
  map_mul' σ τ := by
    apply sgn_unique hy hz
    rw [AlgEquiv.mul_apply, sgn_spec hz τ, map_mul, map_intCast, sgn_spec hz σ]
    push_cast; ring

lemma exists_rat_of_sgn_eq (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} ℚ K] {y₁ y₂ : K}
    (hy₂ : y₂ ≠ 0) {z₁ z₂ : ℤ} (hz₁ : y₁ ^ 2 = (z₁ : K)) (hz₂ : y₂ ^ 2 = (z₂ : K))
    (h : ∀ σ, sgn y₁ σ = sgn y₂ σ) : ∃ r : ℚ, y₁ = (r : K) * y₂ := by
  have := IsCyclotomicExtension.isGalois (S := {k}) (K := ℚ) (L := K)
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finite_of_singleton (n := k) (A := ℚ) (B := K)
  have hmem : y₁ / y₂ ∈ Set.range (algebraMap ℚ K) := by
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    rw [map_div₀, sgn_spec hz₁ σ, sgn_spec hz₂ σ, h σ]
    have : ((sgn y₂ σ : ℤ) : K) ≠ 0 := by
      rcases Int.units_eq_one_or (sgn y₂ σ) with h' | h' <;> simp [h']
    field_simp
  obtain ⟨r, hr⟩ := hmem
  exact ⟨r, by rw [← eq_ratCast (algebraMap ℚ K) r, hr, div_mul_cancel₀ _ hy₂]⟩

lemma eq_of_rat_mul {y₁ y₂ : K} {z₁ z₂ : ℤ} (hz₁ : y₁ ^ 2 = (z₁ : K)) (hz₂ : y₂ ^ 2 = (z₂ : K))
    (hs₁ : Squarefree z₁) (hs₂ : Squarefree z₂) (r : ℚ) (hr : y₁ = (r : K) * y₂) : z₁ = z₂ := by
  have hK : ((z₁ : ℚ) : K) = ((r ^ 2 * z₂ : ℚ) : K) := by
    push_cast; rw [← hz₁, ← hz₂, hr]; ring
  have hQ : (z₁ : ℚ) = r ^ 2 * z₂ := Rat.cast_injective hK
  exact Rat.sq_mul_squarefree_unique hs₁ hs₂ 1 r one_ne_zero (by rw [one_pow, one_mul]; exact hQ)

end sgn

/-! ## Counting characters of order ≤ 2 -/

instance finite_monoidHom {A B : Type*} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) := Finite.of_injective _ DFunLike.coe_injective

lemma card_hom_cyclic_le (H : Type*) [Group H] [IsCyclic H] : Nat.card (H →* ℤˣ) ≤ 2 := by
  obtain ⟨g, hg⟩ := @IsCyclic.exists_generator H _ _
  have hinj : Function.Injective (fun f : H →* ℤˣ => f g) := by
    intro f₁ f₂ h
    refine MonoidHom.ext fun x => ?_
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    simp only [map_zpow]
    exact congrArg (· ^ n) h
  calc Nat.card (H →* ℤˣ) ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective _ hinj
    _ = 2 := by rw [Nat.card_eq_fintype_card]; first | rfl | decide

lemma card_hom_subsingleton_le (H : Type*) [Group H] [Subsingleton H] :
    Nat.card (H →* ℤˣ) ≤ 1 := by
  have : Subsingleton (H →* ℤˣ) :=
    ⟨fun f g => MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]⟩
  exact (Nat.card_le_card_of_injective (fun _ => ()) (fun a b _ => Subsingleton.elim a b)).trans
    (by simp)

/-- The local factors of (Z/k)^x. -/
abbrev Hf (k : ℕ) (p : k.primeFactors) : Type := (ZMod ((p : ℕ) ^ k.factorization p))ˣ

instance (k : ℕ) (p : k.primeFactors) : NeZero ((p : ℕ) ^ k.factorization p) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩

lemma card_hom_units_le (k : ℕ) (hk : Squarefree k) :
    Nat.card ((ZMod k)ˣ →* ℤˣ) ≤ ∏ p ∈ k.primeFactors, (if p = 2 then 1 else 2) := by
  have hk0 : k ≠ 0 := hk.ne_zero
  let E : (ZMod k)ˣ ≃* ((p : k.primeFactors) → Hf k p) :=
    (Units.mapEquiv (ZMod.equivPi (n := k) hk0).toMulEquiv).trans MulEquiv.piUnits
  let Φ : ((ZMod k)ˣ →* ℤˣ) → ((p : k.primeFactors) → (Hf k p →* ℤˣ)) :=
    fun f p => (f.comp E.symm.toMonoidHom).comp (MonoidHom.mulSingle (Hf k) p)
  have hΦ : Function.Injective Φ := by
    intro f g hfg
    have h1 : f.comp E.symm.toMonoidHom = g.comp E.symm.toMonoidHom :=
      MonoidHom.functions_ext _ _ _ fun p x => DFunLike.congr_fun (congr_fun hfg p) x
    refine MonoidHom.ext fun x => ?_
    have := DFunLike.congr_fun h1 (E x)
    simpa using this
  have hle : ∀ p : k.primeFactors, Nat.card (Hf k p →* ℤˣ) ≤ if (p : ℕ) = 2 then 1 else 2 := by
    intro p
    have hp := Nat.prime_of_mem_primeFactors p.2
    split_ifs with h2
    · have he : k.factorization p = 1 := by
        have h1 := hk.natFactorization_le_one p
        have h2 := (hp.dvd_iff_one_le_factorization hk0).mp (Nat.dvd_of_mem_primeFactors p.2)
        omega
      have hcard : Nat.card (Hf k p) = 1 := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, he, pow_one, h2]; rfl
      have : Subsingleton (Hf k p) := (Nat.card_eq_one_iff_unique.mp hcard).1
      exact card_hom_subsingleton_le (Hf k p)
    · have : IsCyclic (Hf k p) := ZMod.isCyclic_units_of_prime_pow p hp h2 _
      exact card_hom_cyclic_le (Hf k p)
  calc Nat.card ((ZMod k)ˣ →* ℤˣ) ≤ Nat.card ((p : k.primeFactors) → (Hf k p →* ℤˣ)) :=
        Nat.card_le_card_of_injective Φ hΦ
    _ = ∏ p : k.primeFactors, Nat.card (Hf k p →* ℤˣ) := Nat.card_pi
    _ ≤ ∏ p : k.primeFactors, (if (p : ℕ) = 2 then 1 else 2) :=
        Finset.prod_le_prod' fun p _ => hle p
    _ = ∏ p ∈ k.primeFactors, (if p = 2 then 1 else 2) :=
        Finset.prod_coe_sort (s := k.primeFactors) (f := fun p => if p = 2 then 1 else 2)

lemma card_hom_gal_le (k : ℕ) (hk : k ≠ 0) (K : Type*) [Field K] [CharZero K]
    [IsCyclotomicExtension {k} ℚ K] :
    Nat.card ((K ≃ₐ[ℚ] K) →* ℤˣ) ≤ Nat.card ((ZMod k)ˣ →* ℤˣ) := by
  have : NeZero k := ⟨hk⟩
  let e := IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hk))
  have hinj : Function.Injective (fun f : (K ≃ₐ[ℚ] K) →* ℤˣ => f.comp e.symm.toMonoidHom) := by
    intro f g h
    refine MonoidHom.ext fun x => ?_
    have := DFunLike.congr_fun h (e x)
    simpa using this
  exact Nat.card_le_card_of_injective _ hinj

/-- The (=>) direction. -/
theorem sqrtInCyclotomic_mp_aux (s : ℤ) (k : ℕ) (hs : Squarefree s) (hk : Squarefree k)
    (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {k} ℚ K]
    (hy : ∃ y : K, y ^ 2 = (s : K)) : s ≡ 1 [ZMOD 4] ∧ s ∣ (k : ℤ) := by
  classical
  have hk0 := hk.ne_zero
  have : NeZero k := ⟨hk0⟩
  have : Finite (K ≃ₐ[ℚ] K) := Finite.of_equiv _ (IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hk0))).symm.toEquiv
  set P := k.primeFactors.filter (fun p => ¬ p = 2) with hP
  have hPp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∣ k := fun p hp => by
    rw [hP, Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact ⟨hp.1.1, hp.2, hp.1.2.1⟩
  have hroot : ∀ p ∈ P, ∃ y : K, y ^ 2 = (pstar p : K) := fun p hp =>
    exists_sq_pstar_cyc k hk0 K p (hPp p hp).1 (hPp p hp).2.1 (hPp p hp).2.2
  let yp : ℕ → K := fun p => if h : p ∈ P then (hroot p h).choose else 1
  have hyp : ∀ p ∈ P, yp p ^ 2 = (pstar p : K) := fun p hp => by
    simp only [yp, dif_pos hp]; exact (hroot p hp).choose_spec
  let yT : Finset ℕ → K := fun T => ∏ p ∈ T, yp p
  have hsub : ∀ T ∈ P.powerset, T ⊆ k.primeFactors := fun T hT =>
    (Finset.mem_powerset.mp hT).trans (Finset.filter_subset _ _)
  have hTp : ∀ T ∈ P.powerset, ∀ p ∈ T, p.Prime := fun T hT p hp =>
    (hPp p (Finset.mem_powerset.mp hT hp)).1
  have hyT : ∀ T ∈ P.powerset, yT T ^ 2 = ((∏ p ∈ T, pstar p : ℤ) : K) := fun T hT => by
    simp only [yT, ← Finset.prod_pow]; push_cast
    exact Finset.prod_congr rfl fun p hp => hyp p (Finset.mem_powerset.mp hT hp)
  have hyT0 : ∀ T ∈ P.powerset, yT T ≠ 0 := fun T hT h => by
    have := hyT T hT; rw [h] at this
    exact prod_pstar_ne_zero T (hTp T hT) (Int.cast_eq_zero.mp (by rw [← this]; ring))
  let Ψ : P.powerset → ((K ≃ₐ[ℚ] K) →* ℤˣ) := fun T =>
    sgnHom (yT T.1) (hyT0 T.1 T.2) _ (hyT T.1 T.2)
  have hΨ : Function.Injective Ψ := by
    rintro ⟨T, hT⟩ ⟨T', hT'⟩ h
    have h' : ∀ σ, sgn (yT T) σ = sgn (yT T') σ := fun σ => DFunLike.congr_fun h σ
    obtain ⟨r, hr⟩ := exists_rat_of_sgn_eq k (hyT0 T' hT') (hyT T hT) (hyT T' hT') h'
    have := eq_of_rat_mul (hyT T hT) (hyT T' hT') (prod_pstar_squarefree k hk T (hsub T hT))
      (prod_pstar_squarefree k hk T' (hsub T' hT')) r hr
    exact Subtype.ext (prod_pstar_injective T T' (hTp T hT) (hTp T' hT') this)
  have hcard : Nat.card ((K ≃ₐ[ℚ] K) →* ℤˣ) ≤ Nat.card P.powerset := by
    calc Nat.card ((K ≃ₐ[ℚ] K) →* ℤˣ) ≤ Nat.card ((ZMod k)ˣ →* ℤˣ) := card_hom_gal_le k hk0 K
      _ ≤ ∏ p ∈ k.primeFactors, (if p = 2 then 1 else 2) := card_hom_units_le k hk
      _ = Nat.card P.powerset := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset, Finset.prod_ite,
          Finset.prod_const_one, Finset.prod_const, one_mul]
  have hbij := hΨ.bijective_of_nat_card_le hcard
  obtain ⟨y, hy⟩ := hy
  have hy0 : y ≠ 0 := fun h => hs.ne_zero (Int.cast_eq_zero.mp (by rw [← hy, h]; ring))
  obtain ⟨⟨T, hT⟩, hTeq⟩ := hbij.2 (sgnHom y hy0 s hy)
  have h' : ∀ σ, sgn y σ = sgn (yT T) σ := fun σ => (DFunLike.congr_fun hTeq σ).symm
  obtain ⟨r, hr⟩ := exists_rat_of_sgn_eq k (hyT0 T hT) hy (hyT T hT) h'
  have hsT := eq_of_rat_mul hy (hyT T hT) hs (prod_pstar_squarefree k hk T (hsub T hT)) r hr
  rw [hsT]
  exact ⟨prod_pstar_modEq T fun p hp => ⟨hTp T hT p hp, (hPp p (Finset.mem_powerset.mp hT hp)).2.1⟩,
    prod_pstar_dvd k hk T (hsub T hT)⟩

end SQRT1

theorem sqrtInCyclotomic_mp : ∀ (s : ℤ) (k : ℕ), Squarefree s → s ≠ 1 → Squarefree k →
    ∀ (K : Type) [Field K] [CharZero K] [IsCyclotomicExtension {k} ℚ K],
      (∃ y : K, y ^ 2 = (s : K)) → s ≡ 1 [ZMOD 4] ∧ s ∣ (k : ℤ) :=
  fun s k hs _ hk K _ _ _ => SQRT1.sqrtInCyclotomic_mp_aux s k hs hk K

theorem sqrtInCyclotomic_mpr : ∀ (s : ℤ) (k : ℕ), Squarefree s → s ≠ 1 → Squarefree k →
    ∀ (K : Type) [Field K] [CharZero K] [IsCyclotomicExtension {k} ℚ K],
      s ≡ 1 [ZMOD 4] ∧ s ∣ (k : ℤ) → ∃ y : K, y ^ 2 = (s : K) :=
  fun s k hs _ hk K _ _ _ h => SQRT1.sqrtInCyclotomic_mpr_aux s k hs hk K h.1 h.2

theorem sqrtInCyclotomic : SqrtInCyclotomic :=
  fun s k hs hs1 hk K _ _ _ =>
    ⟨sqrtInCyclotomic_mp s k hs hs1 hk K, sqrtInCyclotomic_mpr s k hs hs1 hk K⟩

end Artin

#print axioms Artin.sqrtInCyclotomic
