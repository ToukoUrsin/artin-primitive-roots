/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

/-!
# SQRT1, part A: p* is a square in Q(zeta_k) (quadratic Gauss sums), and the (<=) direction
-/

namespace Artin
namespace SQRT1

open Finset

/-- p* = (-1)^((p-1)/2) p. -/
def pstar (p : ℕ) : ℤ := if p % 4 = 1 then (p : ℤ) else -(p : ℤ)

lemma pstar_natAbs (p : ℕ) : (pstar p).natAbs = p := by
  unfold pstar; split_ifs <;> simp

lemma pstar_modEq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : pstar p ≡ 1 [ZMOD 4] := by
  have h := hp.eq_two_or_odd
  unfold pstar Int.ModEq
  split_ifs with h4 <;> omega

lemma quadraticChar_neg_one_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    quadraticChar (ZMod p) (-1) = if p % 4 = 1 then 1 else -1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [quadraticChar_neg_one hF, ZMod.card]
  split_ifs with h
  · exact ZMod.χ₄_nat_one_mod_four h
  · have := (Fact.out : p.Prime).eq_two_or_odd
    exact ZMod.χ₄_nat_three_mod_four (by omega)

/-- Quadratic Gauss sum: p* is a square in any char-0 field containing a primitive p-th root of 1. -/
lemma exists_sq_pstar {F : Type*} [Field F] [CharZero F] (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : F} (hζ : IsPrimitiveRoot ζ p) : ∃ y : F, y ^ 2 = (pstar p : F) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  let χ : MulChar (ZMod p) F := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom F)
  have hχ1 : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := F))).mpr (quadraticChar_ne_one hF)
  have hχ2 : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hψ := AddChar.zmodChar_primitive_of_primitive_root p hζ
  refine ⟨gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one), ?_⟩
  rw [gaussSum_sq hχ1 hχ2 hψ, ZMod.card]
  simp only [χ, MulChar.ringHomComp_apply, quadraticChar_neg_one_eq p hp2, pstar]
  split_ifs <;> simp

/-- For an odd prime p dividing k, p* is a square in Q(zeta_k). -/
lemma exists_sq_pstar_cyc (k : ℕ) (hk : k ≠ 0) (K : Type*) [Field K] [CharZero K]
    [IsCyclotomicExtension {k} ℚ K] (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpk : p ∣ k) :
    ∃ y : K, y ^ 2 = (pstar p : K) := by
  have : NeZero k := ⟨hk⟩
  have := Fact.mk hp
  have hζ := IsCyclotomicExtension.zeta_spec k ℚ K
  exact exists_sq_pstar p hp2 (hζ.pow (Nat.pos_of_ne_zero hk) (Nat.div_mul_cancel hpk).symm)

/-- prod_{p in T} p* is a square in Q(zeta_k) for T a set of odd primes dividing k. -/
lemma exists_sq_prod_pstar (k : ℕ) (hk : k ≠ 0) (K : Type*) [Field K] [CharZero K]
    [IsCyclotomicExtension {k} ℚ K] (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∣ k) :
    ∃ y : K, y ^ 2 = ((∏ p ∈ T, pstar p : ℤ) : K) := by
  refine Finset.prod_induction (fun p => pstar p) (fun z : ℤ => ∃ y : K, y ^ 2 = (z : K))
    ?_ ⟨1, by simp⟩ ?_
  · rintro a b ⟨ya, ha⟩ ⟨yb, hb⟩
    exact ⟨ya * yb, by rw [mul_pow, ha, hb]; push_cast; ring⟩
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hT p hp
    exact exists_sq_pstar_cyc k hk K p h1 h2 h3

lemma prod_pstar_natAbs (T : Finset ℕ) : (∏ p ∈ T, pstar p).natAbs = ∏ p ∈ T, p := by
  rw [Int.natAbs_prod]; exact Finset.prod_congr rfl fun p _ => pstar_natAbs p

lemma prod_pstar_modEq (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) :
    ∏ p ∈ T, pstar p ≡ 1 [ZMOD 4] := by
  refine Finset.prod_induction (fun p => pstar p) (fun z : ℤ => z ≡ 1 [ZMOD 4]) ?_ rfl ?_
  · intro a b ha hb; simpa using ha.mul hb
  · intro p hp; exact pstar_modEq p (hT p hp).1 (hT p hp).2

lemma prod_dvd_of_subset (k : ℕ) (hk : Squarefree k) (T : Finset ℕ) (hT : T ⊆ k.primeFactors) :
    ∏ p ∈ T, p ∣ k := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hk]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hT

lemma prod_pstar_dvd (k : ℕ) (hk : Squarefree k) (T : Finset ℕ) (hT : T ⊆ k.primeFactors) :
    ∏ p ∈ T, pstar p ∣ (k : ℤ) := by
  rw [← Int.natAbs_dvd_natAbs, prod_pstar_natAbs, Int.natAbs_natCast]
  exact prod_dvd_of_subset k hk T hT

lemma prod_pstar_squarefree (k : ℕ) (hk : Squarefree k) (T : Finset ℕ) (hT : T ⊆ k.primeFactors) :
    Squarefree (∏ p ∈ T, pstar p) := by
  rw [← Int.squarefree_natAbs, prod_pstar_natAbs]
  exact hk.squarefree_of_dvd (prod_dvd_of_subset k hk T hT)

lemma prod_pstar_ne_zero (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : ∏ p ∈ T, pstar p ≠ 0 := by
  rw [← Int.natAbs_ne_zero, prod_pstar_natAbs]
  exact Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).ne_zero

lemma prod_pstar_injective (T T' : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (hT' : ∀ p ∈ T', p.Prime)
    (h : ∏ p ∈ T, pstar p = ∏ p ∈ T', pstar p) : T = T' := by
  have h' := congrArg Int.natAbs h
  rw [prod_pstar_natAbs, prod_pstar_natAbs] at h'
  rw [← Nat.primeFactors_prod hT, ← Nat.primeFactors_prod hT', h']

/-- The (<=) direction. -/
theorem sqrtInCyclotomic_mpr_aux (s : ℤ) (k : ℕ) (hs : Squarefree s) (hk : Squarefree k)
    (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {k} ℚ K]
    (h4 : s ≡ 1 [ZMOD 4]) (hdvd : s ∣ (k : ℤ)) : ∃ y : K, y ^ 2 = (s : K) := by
  set T := s.natAbs.primeFactors with hTdef
  have hdvd' : s.natAbs ∣ k := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd; simpa using this
  have hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∣ k := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    refine ⟨hp'.1, ?_, hp'.2.1.trans hdvd'⟩
    rintro rfl
    have h2 : (2 : ℤ) ∣ s := Int.ofNat_dvd_left.mpr hp'.2.1
    unfold Int.ModEq at h4
    omega
  have habs : (∏ p ∈ T, pstar p).natAbs = s.natAbs := by
    rw [prod_pstar_natAbs, hTdef, Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr hs)]
  have hmod := prod_pstar_modEq T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩)
  have hEq : ∏ p ∈ T, pstar p = s := by
    rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
    · exact h
    · exfalso
      unfold Int.ModEq at h4 hmod
      omega
  obtain ⟨y, hy⟩ := exists_sq_prod_pstar k hk.ne_zero K T hT
  exact ⟨y, by rw [hy, hEq]⟩

end SQRT1
end Artin
