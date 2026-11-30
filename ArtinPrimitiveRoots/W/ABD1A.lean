/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.W.GAL

/-!
# ABD1, part A: the elementary squeeze θ ↦ π, and complete splitting in degree 1.
-/

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace Artin

noncomputable section
open scoped Classical

/-- `log N / N → 0` along `ℕ`. -/
lemma ABD1.tendsto_log_div_self :
    Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
  exact (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

lemma ABD1.tendsto_log_nat : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `log log N / log N → 0`. -/
lemma ABD1.tendsto_loglog_div_log :
    Tendsto (fun N : ℕ => Real.log (Real.log N) / Real.log N) atTop (𝓝 0) := by
  exact (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp ABD1.tendsto_log_nat

/-- Elementary squeeze: if `θ_P(N)/N → c` then `π_P(N) log N / N → c`. -/
lemma ABD1.squeeze (P : ℕ → Prop) {_ : DecidablePred P} (c : ℝ)
    (h : Tendsto (fun N : ℕ => (∑ p ∈ N.primesBelow.filter P, Real.log p) / N) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (#(N.primesBelow.filter P) : ℝ) * (Real.log N / N)) atTop (𝓝 c) := by
  set t : ℕ → ℝ := fun N => Real.log (Real.log N) / Real.log N with ht_def
  have ht : Tendsto t atTop (𝓝 0) := ABD1.tendsto_loglog_div_log
  -- lower bound
  have lower : ∀ N : ℕ, (∑ p ∈ N.primesBelow.filter P, Real.log p) / N ≤
      (#(N.primesBelow.filter P) : ℝ) * (Real.log N / N) := by
    intro N
    rw [← mul_div_assoc]
    gcongr
    calc (∑ p ∈ N.primesBelow.filter P, Real.log p)
        ≤ ∑ p ∈ N.primesBelow.filter P, Real.log N := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := (Finset.mem_filter.mp hp).1
          have hpp := Nat.prime_of_mem_primesBelow hp'
          have hlt := Nat.lt_of_mem_primesBelow hp'
          exact Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hlt.le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- upper bound
  have key : ∀ N : ℕ, 3 ≤ N → t N < 1 / 4 →
      (#(N.primesBelow.filter P) : ℝ) * (Real.log N / N) ≤
        (∑ p ∈ N.primesBelow.filter P, Real.log p) / N * (1 - 2 * t N)⁻¹ +
          ((Real.log N)⁻¹ + Real.log N / N) := by
    intro N hN htN
    set θ : ℝ := ∑ p ∈ N.primesBelow.filter P, Real.log p with hθ
    set L : ℝ := Real.log N with hL
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hL1 : 1 < L := by
      rw [hL, Real.lt_log_iff_exp_lt hN0]
      have := Real.exp_one_lt_d9
      linarith
    have hL0 : 0 < L := by linarith
    set x : ℝ := N / L ^ 2 with hx
    have hx0 : 0 < x := by positivity
    have htN' : t N = Real.log L / L := rfl
    have hlogx : Real.log x = L * (1 - 2 * t N) := by
      rw [hx, Real.log_div hN0.ne' (by positivity), Real.log_pow, htN']
      field_simp
      push_cast
      ring
    have h12 : 1 / 2 < 1 - 2 * t N := by linarith
    have hu0 : 0 < 1 - 2 * t N := by linarith
    have hlam0 : 0 < Real.log x := by rw [hlogx]; positivity
    set F := N.primesBelow.filter P with hF
    have hsplit : (#F : ℝ) = (#(F.filter (fun p : ℕ => (p : ℝ) < x)) : ℝ) +
        (#(F.filter (fun p : ℕ => ¬ (p : ℝ) < x)) : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := F) (fun p : ℕ => (p : ℝ) < x)).symm
    have hA : (#(F.filter (fun p : ℕ => (p : ℝ) < x)) : ℝ) ≤ x + 1 := by
      have h1 : F.filter (fun p : ℕ => (p : ℝ) < x) ⊆ range ⌈x⌉₊ := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_range]
        exact Nat.lt_ceil.mpr hp.2
      have h2 := Finset.card_le_card h1
      rw [Finset.card_range] at h2
      have h3 := Nat.ceil_lt_add_one hx0.le
      have h4 : (#(F.filter (fun p : ℕ => (p : ℝ) < x)) : ℝ) ≤ (⌈x⌉₊ : ℝ) := by
        exact_mod_cast h2
      linarith
    have hB : Real.log x * (#(F.filter (fun p : ℕ => ¬ (p : ℝ) < x)) : ℝ) ≤ θ := by
      calc Real.log x * (#(F.filter (fun p : ℕ => ¬ (p : ℝ) < x)) : ℝ)
          = ∑ p ∈ F.filter (fun p : ℕ => ¬ (p : ℝ) < x), Real.log x := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ F.filter (fun p : ℕ => ¬ (p : ℝ) < x), Real.log p := by
            apply Finset.sum_le_sum
            intro p hp
            rw [Finset.mem_filter] at hp
            exact Real.log_le_log hx0 (not_lt.mp hp.2)
        _ ≤ θ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun p _ _ => Real.log_natCast_nonneg p)
    have hB' : (#(F.filter (fun p : ℕ => ¬ (p : ℝ) < x)) : ℝ) ≤ θ / Real.log x := by
      rw [le_div_iff₀ hlam0]; linarith
    have hLN0 : 0 ≤ L / N := by positivity
    have e1 : (x + 1) * (L / N) = L⁻¹ + L / N := by
      rw [hx]; field_simp
    have e2 : θ / Real.log x * (L / N) = θ / N * (1 - 2 * t N)⁻¹ := by
      rw [hlogx]; field_simp
    rw [hsplit, add_mul]
    have i1 := mul_le_mul_of_nonneg_right hA hLN0
    have i2 := mul_le_mul_of_nonneg_right hB' hLN0
    rw [e1] at i1
    rw [e2] at i2
    linarith
  -- limits
  have hr : Tendsto (fun N : ℕ => (1 - 2 * t N)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => 1 - 2 * t N) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_mul 2)
    simpa using h1.inv₀ one_ne_zero
  have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ABD1.tendsto_log_nat
  have hU := (h.mul hr).add (hinv.add ABD1.tendsto_log_div_self)
  rw [mul_one, add_zero, add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hU (Eventually.of_forall lower) ?_
  have hev : ∀ᶠ N : ℕ in atTop, t N < 1 / 4 :=
    ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [eventually_ge_atTop 3, hev] with N hN htN
  exact key N hN htN

/-- In `ℚ(a^{1/1}) = ℚ` every prime splits completely (exactly one prime over `p`). -/
theorem ABD1.splitsCompletely_one (a : ℤ) (p : ℕ) (hp : p.Prime) :
    SplitsCompletely (KummerField a 1) p := by
  have : IsGalois ℚ (KummerField a 1) := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (Ideal.span {(p : ℤ)})
    (𝓞 (KummerField a 1)) (KummerField a 1 ≃ₐ[ℚ] KummerField a 1)
  rw [IsGaloisGroup.card_eq_finrank (KummerField a 1 ≃ₐ[ℚ] KummerField a 1) ℚ (KummerField a 1),
    kummerField_finrank_one] at h
  unfold SplitsCompletely
  rw [kummerField_finrank_one]
  exact Nat.eq_one_of_mul_eq_one_right h

end

end Artin
