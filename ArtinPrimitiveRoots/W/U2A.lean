/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Half-plane non-vanishing of ζ_K from a factorisation of ζ_K into Dirichlet L-functions,
using the one assumed statement of `ArtinPrimitiveRoots.Upstream`.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.Upstream

open Complex Filter Set
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace Artin

/-- The right half-plane `Re s > 0` with the pole `s = 1` removed. -/
def halfPlaneMinusOne : Set ℂ := {s | 0 < s.re} ∩ {1}ᶜ

lemma isOpen_halfPlaneMinusOne : IsOpen halfPlaneMinusOne :=
  (isOpen_lt continuous_const continuous_re).inter isClosed_singleton.isOpen_compl

lemma isPreconnected_halfPlaneMinusOne : IsPreconnected halfPlaneMinusOne := by
  set A : Set ℂ := {s | 0 < s.re} ∩ {s | 0 < s.im}
  set B : Set ℂ := {s | 0 < s.re} ∩ {s | s.im < 0}
  set C : Set ℂ := {s | 1 < s.re}
  set D : Set ℂ := {s | 0 < s.re} ∩ {s | s.re < 1}
  have hA : IsPreconnected A := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hB : IsPreconnected B := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hC : IsPreconnected C := (convex_halfSpace_re_gt 1).isPreconnected
  have hD : IsPreconnected D := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hAC : IsPreconnected (A ∪ C) :=
    IsPreconnected.union' ⟨2 + I, ⟨by simp [A], by simp [A]⟩, by norm_num [C]⟩ hA hC
  have hACD : IsPreconnected (A ∪ C ∪ D) :=
    IsPreconnected.union' ⟨1 / 2 + I, Or.inl ⟨by norm_num [A], by simp [A]⟩,
      by norm_num [D]⟩ hAC hD
  have hACDB : IsPreconnected (A ∪ C ∪ D ∪ B) :=
    IsPreconnected.union' ⟨2 - I, Or.inl (Or.inr (by norm_num [C])),
      by norm_num [B]⟩ hACD hB
  convert hACDB using 1
  ext s
  simp only [halfPlaneMinusOne, A, B, C, D, mem_inter_iff, mem_ofPred_eq, mem_compl_iff,
    mem_singleton_iff, mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy s.im 0 with h | h | h
    · exact Or.inr ⟨h0, h⟩
    · rcases lt_trichotomy s.re 1 with h' | h' | h'
      · exact Or.inl (Or.inr ⟨h0, h'⟩)
      · exact absurd (Complex.ext (by simpa using h') (by simpa using h)) h1
      · exact Or.inl (Or.inl (Or.inr h'))
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
  · rintro (((⟨h0, h⟩ | h) | ⟨h0, h⟩) | ⟨h0, h⟩)
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩

/-- **Reduction to Dirichlet L-functions.** If on `Re s > 1` the Dedekind zeta function of `K`
equals `∏_{i ∈ T} L(s, χ_i) * E(s)` with `E` holomorphic and zero-free on `Re s > 0`
(e.g. a finite product of Euler factors), then every Dedekind zeta function `Z` of `K`
(in the sense of `IsDedekindZeta`) is non-zero on `Re s > 1/2`, `s ≠ 1`. -/
theorem dedekindZeta_ne_zero_of_eq_prod (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (T : Finset ι) (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i)) (E : ℂ → ℂ)
    (hE : DifferentiableOn ℂ E {s | 0 < s.re}) (hE0 : ∀ s : ℂ, 0 < s.re → E s ≠ 0)
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K s =
      (∏ i ∈ T, DirichletCharacter.LFunction (χ i) s) * E s)
    (Z : ℂ → ℂ) (hZ : IsDedekindZeta K Z) (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Z s ≠ 0 := by
  set F : ℂ → ℂ := fun s =>
    (∏ i ∈ T, DirichletCharacter.LFunction (χ i) s) * E s with hFdef
  have hFd : DifferentiableOn ℂ F halfPlaneMinusOne := by
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.mul (DifferentiableAt.fun_finsetProd fun i _ =>
        DirichletCharacter.differentiableAt_LFunction (χ i) z (Or.inl hz1)) ?_
    exact (hE z hz.1).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hz.1)
  have hZd : DifferentiableOn ℂ Z halfPlaneMinusOne := hZ.1.mono inter_subset_right
  have h2 : (2 : ℂ) ∈ halfPlaneMinusOne := ⟨by simp, by norm_num⟩
  have heq : EqOn Z F halfPlaneMinusOne := by
    refine (hZd.analyticOnNhd isOpen_halfPlaneMinusOne).eqOn_of_preconnected_of_eventuallyEq
      (hFd.analyticOnNhd isOpen_halfPlaneMinusOne) isPreconnected_halfPlaneMinusOne h2 ?_
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with z hz
    rw [hZ.2 z hz, hfac z hz]
  have hs0 : 0 < s.re := by linarith
  have hFs : F s ≠ 0 := by
    simp only [hFdef]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) (hE0 s hs0)
    exact LFunction_ne_zero_of_half_lt_re (N i) (χ i) s hs (Or.inr hs1)
  rw [heq ⟨hs0, hs1⟩]
  exact hFs

end Artin
