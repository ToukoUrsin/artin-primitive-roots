/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import ArtinPrimitiveRoots.W.BT3A

/-!
# BT3B: lower bound G q z ≥ log (z + 1) / 4
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Artin.BT3

lemma sum_inv_sq_le_two (z : ℕ) : ∑ b ∈ Icc 1 z, ((b : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h : Icc 1 z = Ioo 0 (z + 1) := by
    ext b
    simp only [mem_Icc, mem_Ioo]
    omega
  rw [h]
  calc ∑ b ∈ Ioo 0 (z + 1), ((b : ℝ) ^ 2)⁻¹ ≤ 2 / (((0 : ℕ) : ℝ) + 1) :=
        sum_Ioo_inv_sq_le 0 (z + 1)
    _ = 2 := by norm_num

lemma sum_inv_le_two_sum_sqfree (q z : ℕ) :
    ∑ n ∈ Dset q z, (n : ℝ)⁻¹ ≤ 2 * ∑ a ∈ Dset q z with Squarefree a, (a : ℝ)⁻¹ := by
  have key : ∀ n : ℕ, 0 < n →
      ∃ p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ p.2 ^ 2 * p.1 = n ∧ Squarefree p.1 := by
    intro n hn
    obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
    exact ⟨(a, b), ha, hb, hab, hsq⟩
  choose! f hf using key
  have hinj : Set.InjOn f (Dset q z : Set ℕ) := by
    intro n hn m hm h
    have h1 := (hf n (pos_of_mem_Dset hn)).2.2.1
    have h2 := (hf m (pos_of_mem_Dset hm)).2.2.1
    rw [← h1, ← h2, h]
  have hsub : (Dset q z).image f ⊆ ({a ∈ Dset q z | Squarefree a}) ×ˢ Icc 1 z := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hp
    obtain ⟨h1, h2, h3, h4⟩ := hf n (pos_of_mem_Dset hn)
    have hnz := le_of_mem_Dset hn
    rw [mem_product, mem_filter, mem_Icc]
    refine ⟨⟨Dset_dvd hn (Dvd.intro_left _ h3), h4⟩, h2, ?_⟩
    calc (f n).2 ≤ (f n).2 ^ 2 * (f n).1 := by nlinarith
      _ = n := h3
      _ ≤ z := hnz
  calc ∑ n ∈ Dset q z, (n : ℝ)⁻¹
      = ∑ n ∈ Dset q z, (((f n).1 : ℝ) * ((f n).2 : ℝ) ^ 2)⁻¹ := by
        apply sum_congr rfl
        intro n hn
        obtain ⟨-, -, h3, -⟩ := hf n (pos_of_mem_Dset hn)
        congr 1
        calc (n : ℝ) = (((f n).2 ^ 2 * (f n).1 : ℕ) : ℝ) := by rw [h3]
          _ = _ := by push_cast; ring
    _ = ∑ p ∈ (Dset q z).image f, ((p.1 : ℝ) * (p.2 : ℝ) ^ 2)⁻¹ := (sum_image (f := fun p : ℕ × ℕ => ((p.1 : ℝ) * (p.2 : ℝ) ^ 2)⁻¹) hinj).symm
    _ ≤ ∑ p ∈ ({a ∈ Dset q z | Squarefree a}) ×ˢ Icc 1 z, ((p.1 : ℝ) * (p.2 : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ = (∑ a ∈ Dset q z with Squarefree a, (a : ℝ)⁻¹) * ∑ b ∈ Icc 1 z, ((b : ℝ) ^ 2)⁻¹ := by
        rw [sum_product, sum_mul_sum]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        dsimp only
        rw [mul_inv]
    _ ≤ (∑ a ∈ Dset q z with Squarefree a, (a : ℝ)⁻¹) * 2 := by
        apply mul_le_mul_of_nonneg_left (sum_inv_sq_le_two z)
        exact sum_nonneg (fun a _ => by positivity)
    _ = 2 * ∑ a ∈ Dset q z with Squarefree a, (a : ℝ)⁻¹ := by ring

lemma harmonic_le_two_sum_D {q z : ℕ} (hq : 2 ≤ q) :
    ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ ≤ 2 * ∑ n ∈ Dset q z, (n : ℝ)⁻¹ := by
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 z) (fun n => ¬ q ∣ n) (fun n => (n : ℝ)⁻¹)
  have hmult : ∑ n ∈ Icc 1 z with ¬¬ q ∣ n, (n : ℝ)⁻¹ ≤ (1 / 2) * ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := by
    have hsub : {n ∈ Icc 1 z | ¬¬ q ∣ n} ⊆ (Icc 1 z).image (fun j => q * j) := by
      intro n hn
      rw [mem_filter, mem_Icc, not_not] at hn
      obtain ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩ := hn
      refine mem_image.2 ⟨j, mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with h | h
        · subst h
          simp at h1
        · exact h
      · nlinarith
    calc ∑ n ∈ Icc 1 z with ¬¬ q ∣ n, (n : ℝ)⁻¹
        ≤ ∑ n ∈ (Icc 1 z).image (fun j => q * j), (n : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
      _ = ∑ j ∈ Icc 1 z, ((q * j : ℕ) : ℝ)⁻¹ := by
          rw [sum_image]
          intro a _ b _ h
          exact Nat.eq_of_mul_eq_mul_left (by omega) h
      _ ≤ ∑ j ∈ Icc 1 z, (1 / 2) * (j : ℝ)⁻¹ := by
          apply sum_le_sum
          intro j hj
          have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
          rw [Nat.cast_mul, mul_inv]
          have : (q : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [one_div]
            exact inv_anti₀ (by norm_num) hq2
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (1 / 2) * ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := by rw [mul_sum]
  have hD : ∑ n ∈ Icc 1 z with ¬ q ∣ n, (n : ℝ)⁻¹ = ∑ n ∈ Dset q z, (n : ℝ)⁻¹ := rfl
  linarith

lemma G_ge_log {q z : ℕ} (hq : 2 ≤ q) : Real.log ((z : ℝ) + 1) / 4 ≤ G q z := by
  have h1 : Real.log ((z : ℝ) + 1) ≤ ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := by
    have := log_add_one_le_harmonic z
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    exact this
  have h2 := harmonic_le_two_sum_D (z := z) hq
  have h3 := sum_inv_le_two_sum_sqfree q z
  have h4 : ∑ a ∈ Dset q z with Squarefree a, (a : ℝ)⁻¹ ≤ G q z := by
    unfold G
    calc ∑ a ∈ Dset q z with Squarefree a, (a : ℝ)⁻¹
        ≤ ∑ a ∈ Dset q z with Squarefree a, (μ a : ℝ) ^ 2 / (Nat.totient a : ℝ) := by
          apply sum_le_sum
          intro a ha
          rw [mem_filter] at ha
          have hμ : (μ a : ℝ) ^ 2 = 1 := by
            exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree ha.2
          rw [hμ, one_div]
          have hpos : (0 : ℝ) < Nat.totient a := by
            exact_mod_cast Nat.totient_pos.2 (pos_of_mem_Dset ha.1)
          exact inv_anti₀ hpos (by exact_mod_cast Nat.totient_le a)
      _ ≤ ∑ a ∈ Dset q z, (μ a : ℝ) ^ 2 / (Nat.totient a : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => by positivity)
  linarith

end Artin.BT3
