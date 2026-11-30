/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

The full `DedekindZetaRH` from non-vanishing on the half-plane `Re s > 1/2`, given the functional
equation of `ζ_K` in the form proved (for every number field) in AxiomMath/DedekindZetaZeroFree: a
self-dual weak FE pair of weight 1 (Mathlib's `WeakFEPair`) whose Mellin transform is
`γ_K(s) ζ_K(s)` on `Re s > 1`. That form is the hypothesis `U3_ZetaThetaPair K` below;
`W/U3FE.lean` proves it. For the fields `ℚ(ζ_k, a^{1/k})`, `k ≤ 2`, the half-plane statement comes
from `W/U2Q.lean`.

The Gamma factors and the reflection lemma (`U3_zetaGammaFactor`, `U3_zetaGammaReciprocal`, their two
lemmas and `U3_selfDual_reflection`) are copied, with changes, from AxiomMath/DedekindZetaZeroFree
(https://github.com/AxiomMath/DedekindZetaZeroFree), commit
15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4, files `DedekindZetaZeroFree/LFunctions/Dedekind/GammaFactors.lean`,
`DedekindZetaZeroFree/LFunctions/Dedekind/ReciprocalGammaFactor.lean` and
`DedekindZetaZeroFree/HarmonicAnalysis/Mellin/WeakPairPoleClearing.lean`, Apache License 2.0 (that
repository names no copyright holder; see the NOTICE file). Changes, made on 29 November 2026: the
module-system keywords were dropped, the names got the prefix `U3_`, and the reflection lemma was
restated for a self-dual pair of weight 1.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.W.U2Q

open Filter Topology NumberField ArtinPrimitiveRootsConjecture Polynomial
open scoped NumberField

namespace Artin

noncomputable section

/-- The archimedean factor of `ζ_K` (verbatim `DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor`). -/
def U3_zetaGammaFactor (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2)) *
    Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
    Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K

/-- Its reciprocal, an entire function. -/
def U3_zetaGammaReciprocal (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2)) *
    (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
    (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K

/-- Hecke's functional equation for `ζ_K`, in the form proved by DedekindZetaZeroFree
(`zeta_mixedThetaModel` + `mixedThetaPair_global_selfDual`): a self-dual weak FE pair of
weight 1 whose Mellin transform is `γ_K(s) ζ_K(s)` on `Re s > 1`. -/
def U3_ZetaThetaPair (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ P : WeakFEPair ℂ, P.k = 1 ∧ P.g = P.f ∧ P.g₀ = P.f₀ ∧ P.ε = 1 ∧
    ∀ s : ℂ, 1 < s.re → HasMellin (fun t : ℝ => P.f t - P.f₀) s
      (U3_zetaGammaFactor K s * NumberField.dedekindZeta K s)

/-- The functional equation for every number field. -/
def U3_DedekindFE : Prop := ∀ (K : Type) [Field K] [NumberField K], U3_ZetaThetaPair K

theorem U3_zetaGammaReciprocal_differentiable (K : Type) [Field K] [NumberField K] :
    Differentiable ℂ (U3_zetaGammaReciprocal K) := by
  have hc : ((|NumberField.discr K| : ℤ) : ℂ) ≠ 0 := by
    simp [NumberField.discr_ne_zero K]
  unfold U3_zetaGammaReciprocal
  refine Differentiable.mul (Differentiable.mul ?_ ?_) ?_
  · exact (differentiable_id.neg.div_const 2).const_cpow (Or.inl hc)
  · exact (Complex.differentiable_Gammaℝ_inv.pow _)
  · exact (Complex.differentiable_Gammaℂ_inv.pow _)

theorem U3_zetaGammaReciprocal_mul_factor (K : Type) [Field K] [NumberField K]
    (s : ℂ) (hs0 : 0 < s.re) :
    U3_zetaGammaReciprocal K s * U3_zetaGammaFactor K s = 1 := by
  have hc : ((|NumberField.discr K| : ℤ) : ℂ) ≠ 0 := by
    simp [NumberField.discr_ne_zero K]
  have hGℝ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hGℂ : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))))
      (Complex.Gamma_ne_zero_of_re_pos hs0)
  have hc1 : ((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
      ((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hc, show -s / 2 + s / 2 = 0 by ring, Complex.cpow_zero]
  have hℝ : (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
      Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℝ, one_pow]
  have hℂ : (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
      Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℂ, one_pow]
  unfold U3_zetaGammaReciprocal U3_zetaGammaFactor
  calc (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
        (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K) *
      (((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2) *
        Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K)
      = (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
          ((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2)) *
        ((Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
          Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K) *
        ((Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K) := by ring
    _ = 1 := by rw [hc1, hℝ, hℂ, one_mul, one_mul]

/-- Reflection `Λ(s) = Λ(1 - s)` for a self-dual weak FE pair of weight 1
(copied from DedekindZetaZeroFree `weakFEPair_selfDual_reflection`). -/
theorem U3_selfDual_reflection (P : WeakFEPair ℂ) (hk : P.k = 1)
    (hg : P.g = P.f) (hg₀ : P.g₀ = P.f₀) (hε : P.ε = 1) :
    ∀ s : ℂ, s ≠ 0 → s ≠ 1 → P.Λ s = P.Λ (1 - s) := by
  have hsymm : P.symm.Λ = P.Λ := by
    unfold WeakFEPair.Λ WeakFEPair.Λ₀ WeakFEPair.f_modif
    simp only [WeakFEPair.symm_f, WeakFEPair.symm_f₀,
      WeakFEPair.symm_g₀, WeakFEPair.symm_k, WeakFEPair.symm_ε, hg, hg₀, hε, inv_one]
  intro s _ _
  have h := P.functional_equation (1 - s)
  simpa [hk, hε, hsymm] using h

/-- Functional equation + nonvanishing on `Re s > 1/2` give the full RH for `ζ_K`. -/
theorem U3_dedekindZetaRH_of_thetaPair (K : Type) [Field K] [NumberField K]
    (hFE : U3_ZetaThetaPair K)
    (hhalf : ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → Z s ≠ 0) :
    DedekindZetaRH K := by
  obtain ⟨P, hk, hg, hg₀, hε, hM⟩ := hFE
  intro Z hZ s hs0 hs1 hZs
  have hΛ : ∀ z : ℂ, 1 < z.re → P.Λ z = U3_zetaGammaFactor K z * dedekindZeta K z := by
    intro z hz
    have h1 := (P.hasMellin (s := z) (by rw [hk]; exact hz)).2
    have h2 := (hM z hz).2
    exact h1.symm.trans h2
  have hV : IsPreconnected ({0, 1}ᶜ : Set ℂ) :=
    (Set.Countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (Set.toFinite _).countable).isPreconnected
  have hopen : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
  have hmemV : ∀ z : ℂ, z ∈ ({0, 1}ᶜ : Set ℂ) ↔ z ≠ 0 ∧ z ≠ 1 := by
    intro z
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have heq : Set.EqOn Z (fun z ↦ U3_zetaGammaReciprocal K z * P.Λ z) ({0, 1}ᶜ : Set ℂ) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
      ((hZ.1.mono ?_).analyticOnNhd hopen) ?_ hV (z₀ := 2) ((hmemV 2).2 (by norm_num)) ?_
    · intro z hz
      exact ((hmemV z).1 hz).2
    · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hopen
      have hz' := (hmemV z).1 hz
      exact ((U3_zetaGammaReciprocal_differentiable K z).mul
        (P.differentiableAt_Λ (Or.inl hz'.1)
          (Or.inl (by rw [hk, Complex.ofReal_one]; exact hz'.2)))).differentiableWithinAt
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (2 : ℂ) ∈ {b : ℂ | (1 : ℝ) < b.re} by norm_num)] with z hz
      have hz1 : (1 : ℝ) < z.re := hz
      rw [hΛ z hz1, ← mul_assoc,
        U3_zetaGammaReciprocal_mul_factor K z (by linarith), one_mul, hZ.2 z hz1]
  have hs0' : s ≠ 0 := by rintro rfl; simp at hs0
  have hs1' : s ≠ 1 := by rintro rfl; simp at hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hRs : U3_zetaGammaReciprocal K s ≠ 0 := by
      intro h0
      have h := U3_zetaGammaReciprocal_mul_factor K s hs0
      rw [h0, zero_mul] at h
      exact zero_ne_one h
    have hΛs : P.Λ s = 0 := by
      have h := heq ((hmemV s).2 ⟨hs0', hs1'⟩)
      rw [hZs] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hRs
    have hrefl := U3_selfDual_reflection P hk hg hg₀ hε s hs0' hs1'
    have ht0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1')
    have ht1 : 1 - s ≠ 1 := by
      intro h
      apply hs0'
      linear_combination -h
    have hZt : Z (1 - s) = 0 := by
      rw [heq ((hmemV (1 - s)).2 ⟨ht0, ht1⟩)]
      show U3_zetaGammaReciprocal K (1 - s) * P.Λ (1 - s) = 0
      rw [← hrefl, hΛs, mul_zero]
    exact hhalf Z hZ (1 - s) (by rw [Complex.sub_re, Complex.one_re]; linarith) ht1 hZt
  · exact hhalf Z hZ s hgt hs1' hZs

/-! ### The fields `ℚ(ζ_k, a^{1/k})`, `k ≤ 2` -/

/-- Half-plane nonvanishing for `ℚ(ζ_k, a^{1/k})`, `k ∈ {1, 2}`, from the one assumed statement of
`Upstream.lean`: these fields are `ℚ` or `ℚ(√a)`, whose zeta functions are `ζ` and `ζ · L(χ_a)`
up to finitely many Euler factors (`W/U2Q.lean`). -/
theorem U3_kummer_le_two_ne_zero (a : ℤ) (k : ℕ) (hk : k = 1 ∨ k = 2) (Z : ℂ → ℂ)
    (hZ : IsDedekindZeta (KummerField a k) Z) (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Z s ≠ 0 := by
  rcases hk with rfl | rfl
  · haveI : IsGalois ℚ (KummerField a 1) := kummerGalois a 1
    exact dedekindZeta_ne_zero_of_finrank_one _ (kummerField_finrank_one a) Z hZ s hs hs1
  · exact dedekindZeta_ne_zero_kummerField_two a Z hZ s hs hs1

/-- **(b), conditional on the functional equation**: RH for `ζ_{ℚ(√a)}`. -/
theorem dedekindZetaRH_kummerField_two' (hFE : U3_DedekindFE) :
    ∀ a : ℤ, DedekindZetaRH (KummerField a 2) := fun a ↦
  U3_dedekindZetaRH_of_thetaPair _ (hFE _)
    (fun Z hZ s hs hs1 ↦ U3_kummer_le_two_ne_zero a 2 (Or.inr rfl) Z hZ s hs hs1)

theorem dedekindZetaRH_kummerField_one' (hFE : U3_DedekindFE) :
    ∀ a : ℤ, DedekindZetaRH (KummerField a 1) := fun a ↦
  U3_dedekindZetaRH_of_thetaPair _ (hFE _)
    (fun Z hZ s hs hs1 ↦ U3_kummer_le_two_ne_zero a 1 (Or.inl rfl) Z hZ s hs hs1)

/-- Hooley's hypothesis from its `k ≥ 3` part, conditional on the functional equation `U3_DedekindFE`. -/
theorem hooleyHypothesis_of_geThree' (hFE : U3_DedekindFE) :
    ∀ a : ℤ, HooleyHypothesisGeThree a → HooleyHypothesis a := by
  intro a h k hk
  by_cases h3 : 3 ≤ k
  · exact h k hk h3
  · have hk0 : k ≠ 0 := by
      rintro rfl
      exact not_squarefree_zero hk
    have h12 : k = 1 ∨ k = 2 := by omega
    rcases h12 with rfl | rfl
    · exact dedekindZetaRH_kummerField_one' hFE a
    · exact dedekindZetaRH_kummerField_two' hFE a

end

end Artin

#print axioms Artin.U3_kummer_le_two_ne_zero
#print axioms Artin.dedekindZetaRH_kummerField_two'
#print axioms Artin.hooleyHypothesis_of_geThree'
