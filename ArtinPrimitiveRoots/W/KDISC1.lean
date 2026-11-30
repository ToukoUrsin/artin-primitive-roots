/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

`KummerDiscBound`: |d_K| ≤ (q²|a|)^[K:ℚ] for K = ℚ(ζ_q, a^{1/q}), q prime.

The proof of `kummerDiscBound` follows the lemmas `qfx`, `qj3`, `qkw`, `qno` of the file
`proofs/ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i.lean` of
lefttosolve2/open-math-agents (https://github.com/lefttosolve2/open-math-agents), commit
f9b050eddd58ec2f77247bd1d093f3dc21da250b (29 November 2026, GitHub account parker-spec),
Apache License 2.0, Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Changes, made on 29 and 30 November 2026: ported to Lean 4.36.0 and Mathlib fc4f59e5 and restated for
the definitions of this project; on 30 November 2026 the helper lemmas of the namespace `KDISC1` were
written afresh from the mathematics. See also the NOTICE file.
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
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.W.GAL

open Polynomial NumberField IntermediateField Ideal
open scoped NumberField

namespace Artin
namespace KDISC1

variable {a : ℤ} {k : ℕ}

/-- The `k`-th roots of `a` in the Kummer field are the `ζ ^ i * α`, for `ζ` a primitive `k`-th
root of unity and `α` one `k`-th root of `a`. -/
lemma root_eq_pow_mul (hk : 0 < k) {ζ α r : KummerField a k} (hζ : IsPrimitiveRoot ζ k)
    (hα : α ^ k = a) (hr : r ^ k = a) : ∃ i : ℕ, ζ ^ i * α = r := by
  have hmem : r ∈ nthRoots k (a : KummerField a k) := (mem_nthRoots hk).mpr hr
  rw [hζ.nthRoots_eq hα, Multiset.mem_map] at hmem
  obtain ⟨i, -, hi⟩ := hmem
  exact ⟨i, hi⟩

/-- `ℚ(ζ)[α]` is the whole Kummer field, because it contains every root of `X ^ k - a`. -/
lemma adjoin_root_eq_top (hk : k ≠ 0) {ζ α : KummerField a k} (hζ : IsPrimitiveRoot ζ k)
    (hα : α ^ k = a) : Algebra.adjoin ℚ⟮ζ⟯ {α} = ⊤ := by
  have hζmem : ζ ∈ Algebra.adjoin ℚ⟮ζ⟯ {α} :=
    Subalgebra.algebraMap_mem _ (⟨ζ, mem_adjoin_simple_self ℚ ζ⟩ : ℚ⟮ζ⟯)
  have hαmem : α ∈ Algebra.adjoin ℚ⟮ζ⟯ {α} := Algebra.subset_adjoin (Set.mem_singleton α)
  have hroots : (X ^ k - C (a : ℚ)).rootSet (KummerField a k) ⊆
      ((Algebra.adjoin ℚ⟮ζ⟯ {α}).restrictScalars ℚ : Set (KummerField a k)) := by
    intro r hr
    have hr' : r ^ k = (a : KummerField a k) := by
      have h0 := (mem_rootSet.mp hr).2
      simpa [sub_eq_zero] using h0
    obtain ⟨i, rfl⟩ := root_eq_pow_mul (Nat.pos_of_ne_zero hk) hζ hα hr'
    show ζ ^ i * α ∈ Algebra.adjoin ℚ⟮ζ⟯ {α}
    exact mul_mem (pow_mem hζmem i) hαmem
  have hsplit : Algebra.adjoin ℚ ((X ^ k - C (a : ℚ)).rootSet (KummerField a k)) = ⊤ :=
    IsSplittingField.adjoin_rootSet _ _
  apply Subalgebra.restrictScalars_injective ℚ
  rw [Subalgebra.restrictScalars_top, eq_top_iff, ← hsplit]
  exact Algebra.adjoin_le hroots

/-- If `u` generates `L` over `E` and a polynomial `f` over `𝓞 E` vanishes at `u`, then `f'(u)`
lies in the different ideal: `f = m * g` with `m` the minimal polynomial of `u`, so
`f'(u) = m'(u) * g(u)`, and `m'(u)` lies in the different. -/
lemma aeval_derivative_mem_different (E L : Type) [Field E] [Field L] [NumberField E]
    [NumberField L] [Algebra E L] (u : 𝓞 L)
    (hgen : Algebra.adjoin E {algebraMap (𝓞 L) L u} = ⊤) (f : (𝓞 E)[X]) (hf : aeval u f = 0) :
    aeval u (derivative f) ∈ differentIdeal (𝓞 E) (𝓞 L) := by
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd
    (Algebra.IsIntegral.isIntegral u : IsIntegral (𝓞 E) u) hf
  have key : aeval u (derivative (minpoly (𝓞 E) u * g)) =
      aeval u (derivative (minpoly (𝓞 E) u)) * aeval u g := by
    simp [derivative_mul, minpoly.aeval]
  rw [key]
  exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 E) E L u hgen)

/-- A non-zero rational integer lying in an ideal of `𝓞 L` bounds the norm of that ideal. -/
lemma absNorm_le_of_intCast_mem {L : Type} [Field L] [NumberField L] (I : Ideal (𝓞 L)) {z : ℤ}
    (hz : z ≠ 0) (hmem : (z : 𝓞 L) ∈ I) : absNorm I ≤ z.natAbs ^ Module.finrank ℚ L := by
  have hmem' : ((z.natAbs : ℕ) : 𝓞 L) ∈ I := by
    obtain ⟨c, hc⟩ := (Int.dvd_natAbs_self : z ∣ (z.natAbs : ℤ))
    rw [← Int.cast_natCast, hc, Int.cast_mul]
    exact I.mul_mem_right _ hmem
  have hdiv : absNorm I ∣ z.natAbs ^ Module.finrank ℚ L := by
    have h := absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem I).mpr hmem')
    rwa [absNorm_span_natCast, RingOfIntegers.rank] at h
  exact Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr hz) _) hdiv

/-- **Bound for the relative different.** If `u ∈ 𝓞 L` generates `L` over `E` and `u ^ q = a`, then
`q * a = u * f'(u)` for `f = X ^ q - a` lies in the different of `L / E`, whose norm is therefore
at most `(q |a|) ^ [L : ℚ]`. -/
lemma absNorm_differentIdeal_le (E L : Type) [Field E] [Field L] [NumberField E] [NumberField L]
    [Algebra E L] (u : 𝓞 L) {a : ℤ} {q : ℕ} (hq : 0 < q) (ha : a ≠ 0) (hpow : u ^ q = (a : 𝓞 L))
    (htop : Algebra.adjoin E {algebraMap (𝓞 L) L u} = ⊤) :
    (differentIdeal (𝓞 E) (𝓞 L)).absNorm ≤ (q * a.natAbs) ^ (Module.finrank ℚ L) := by
  have hroot : aeval u (X ^ q - C (a : 𝓞 E)) = 0 := by simp [hpow]
  have hder := aeval_derivative_mem_different E L u htop _ hroot
  have hval : aeval u (derivative (X ^ q - C (a : 𝓞 E))) = (q : 𝓞 L) * u ^ (q - 1) := by
    simp [derivative_X_pow]
  have hmem : (((q : ℤ) * a : ℤ) : 𝓞 L) ∈ differentIdeal (𝓞 E) (𝓞 L) := by
    have h := Ideal.mul_mem_left _ u hder
    rw [hval, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hq, hpow] at h
    exact_mod_cast h
  have h := absNorm_le_of_intCast_mem _ (mul_ne_zero (by exact_mod_cast hq.ne') ha) hmem
  simpa [Int.natAbs_mul] using h

end KDISC1

open KDISC1 in
theorem kummerDiscBound : KummerDiscBound := by
  intro a q ha hq
  let K := KummerField a q
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_kummerField a q ha hq.ne_zero
  obtain ⟨α, hα⟩ := exists_root_kummerField a q ha hq.ne_zero
  let E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {q} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let u : 𝓞 K := ⟨α, X ^ q - C a, monic_X_pow_sub_C _ hq.ne_zero, by
    change aeval α (X ^ q - C a) = 0; simp [hα]⟩
  have hu : u ^ q = (a : 𝓞 K) := by
    apply Subtype.ext
    change algebraMap (𝓞 K) K (u ^ q) = algebraMap (𝓞 K) K (a : 𝓞 K)
    exact (map_pow _ u q).trans (hα.trans (map_intCast (algebraMap (𝓞 K) K) a).symm)
  have H := absNorm_differentIdeal_le E K u hq.pos ha hu (adjoin_root_eq_top hq.ne_zero hζ hα)
  have hE : (NumberField.discr E).natAbs = q ^ (q - 2) := by
    rw [IsCyclotomicExtension.Rat.discr_prime q E]
    simp [Int.natAbs_mul]
  have hdeg : (q - 2) * Module.finrank E K ≤ Module.finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ E K]
    apply Nat.mul_le_mul_right
    have hE' : Module.finrank ℚ E = q.totient :=
      IsCyclotomicExtension.finrank E (cyclotomic.irreducible_rat hq.pos)
    rw [hE', Nat.totient_prime hq]
    omega
  change (NumberField.discr K).natAbs ≤ _
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) K (𝓞 K), hE,
    ← pow_mul]
  calc
    _ ≤ (q * a.natAbs) ^ Module.finrank ℚ K * q ^ Module.finrank ℚ K :=
      Nat.mul_le_mul H (Nat.pow_le_pow_right hq.pos hdeg)
    _ = _ := by rw [← mul_pow]; ring

end Artin

#print axioms Artin.kummerDiscBound
