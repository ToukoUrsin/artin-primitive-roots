/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib

/-!
# BT3A: algebra of the Selberg Lambda^2 sieve used for WeakBrunTitchmarsh
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Artin.BT3

/-- The sieving range {d ∈ [1, z] : q ∤ d} (closed under taking divisors). -/
def Dset (q z : ℕ) : Finset ℕ := {d ∈ Icc 1 z | ¬ q ∣ d}

lemma mem_Dset {q z d : ℕ} : d ∈ Dset q z ↔ (1 ≤ d ∧ d ≤ z) ∧ ¬ q ∣ d := by
  simp [Dset]

lemma Dset_dvd {q z d e : ℕ} (he : e ∈ Dset q z) (hd : d ∣ e) : d ∈ Dset q z := by
  rw [mem_Dset] at he ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := he
  exact ⟨⟨Nat.pos_of_dvd_of_pos hd h1, (Nat.le_of_dvd h1 hd).trans h2⟩, fun h => h3 (h.trans hd)⟩

lemma pos_of_mem_Dset {q z d : ℕ} (h : d ∈ Dset q z) : 0 < d := (mem_Dset.1 h).1.1

lemma le_of_mem_Dset {q z d : ℕ} (h : d ∈ Dset q z) : d ≤ z := (mem_Dset.1 h).1.2

lemma one_mem_Dset {q z : ℕ} (hq : 2 ≤ q) (hz : 1 ≤ z) : 1 ∈ Dset q z := by
  rw [mem_Dset]
  refine ⟨⟨le_rfl, hz⟩, ?_⟩
  intro h
  have := Nat.le_of_dvd one_pos h
  omega

lemma card_Dset_le (q z : ℕ) : #(Dset q z) ≤ z := by
  unfold Dset
  calc #({d ∈ Icc 1 z | ¬ q ∣ d}) ≤ #(Icc 1 z) := card_filter_le _ _
    _ = z := by simp

lemma sum_moebius_divisors (n : ℕ) :
    ∑ i ∈ n.divisors, (μ i : ℝ) = if n = 1 then 1 else 0 := by
  have h : ∑ i ∈ n.divisors, μ i = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  have h2 : ((∑ i ∈ n.divisors, μ i : ℤ) : ℝ) = ((if n = 1 then 1 else 0 : ℤ) : ℝ) := by rw [h]
  rw [Int.cast_sum] at h2
  rw [h2]
  split_ifs <;> simp

lemma inner_moebius {q z k e : ℕ} (hk : k ∈ Dset q z) (he : e ∈ Dset q z) :
    ∑ d ∈ Dset q z with (k ∣ d ∧ d ∣ e), (μ (e / d) : ℝ) = if e = k then 1 else 0 := by
  have hk0 := pos_of_mem_Dset hk
  have he0 := pos_of_mem_Dset he
  by_cases hke : k ∣ e
  · obtain ⟨t, rfl⟩ := hke
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at he0)
    have hset : {d ∈ Dset q z | k ∣ d ∧ d ∣ k * t} = t.divisors.image (k * ·) := by
      ext d
      simp only [mem_filter, mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨-, ⟨s, rfl⟩, hd⟩
        exact ⟨s, ⟨Nat.dvd_of_mul_dvd_mul_left hk0 hd, ht0.ne'⟩, rfl⟩
      · rintro ⟨s, ⟨hs, -⟩, rfl⟩
        exact ⟨Dset_dvd he (Nat.mul_dvd_mul_left k hs), dvd_mul_right k s,
          Nat.mul_dvd_mul_left k hs⟩
    have hterm : ∀ s ∈ t.divisors, (μ (k * t / (k * s)) : ℝ) = μ (t / s) := by
      intro s _
      rw [Nat.mul_div_mul_left _ _ hk0]
    have hiff : k * t = k ↔ t = 1 :=
      ⟨fun h => Nat.eq_of_mul_eq_mul_left hk0 (by rw [h, mul_one]), fun h => by rw [h, mul_one]⟩
    calc ∑ d ∈ Dset q z with (k ∣ d ∧ d ∣ k * t), (μ (k * t / d) : ℝ)
        = ∑ s ∈ t.divisors, (μ (t / s) : ℝ) := by
          rw [hset, sum_image]
          · exact sum_congr rfl hterm
          · intro a _ b _ h
            exact Nat.eq_of_mul_eq_mul_left hk0 h
      _ = ∑ s ∈ t.divisors, (μ s : ℝ) := Nat.sum_div_divisors t (fun s => (μ s : ℝ))
      _ = if k * t = k then 1 else 0 := by
          rw [sum_moebius_divisors]
          simp only [hiff]
  · rw [sum_eq_zero, if_neg]
    · rintro rfl
      exact hke dvd_rfl
    · intro d hd
      rw [mem_filter] at hd
      exact absurd (hd.2.1.trans hd.2.2) hke

/-- G = sum over k ∈ D of μ(k)^2 / φ(k). -/
noncomputable def G (q z : ℕ) : ℝ := ∑ k ∈ Dset q z, (μ k : ℝ) ^ 2 / (Nat.totient k : ℝ)

/-- Selberg's optimal y-weights. -/
noncomputable def yw (q z k : ℕ) : ℝ := (μ k : ℝ) / ((Nat.totient k : ℝ) * G q z)

/-- Selberg's lambda-weights. -/
noncomputable def lam (q z d : ℕ) : ℝ :=
  (d : ℝ) * ∑ e ∈ Dset q z with d ∣ e, (μ (e / d) : ℝ) * yw q z e

lemma G_ge_one {q z : ℕ} (hq : 2 ≤ q) (hz : 1 ≤ z) : 1 ≤ G q z := by
  unfold G
  have h1 := one_mem_Dset hq hz
  calc (1 : ℝ) = (μ 1 : ℝ) ^ 2 / (Nat.totient 1 : ℝ) := by simp
    _ ≤ _ := single_le_sum (f := fun k => (μ k : ℝ) ^ 2 / (Nat.totient k : ℝ))
        (fun k _ => by positivity) h1

lemma totient_ne_zero_of_mem {q z k : ℕ} (hk : k ∈ Dset q z) : (Nat.totient k : ℝ) ≠ 0 := by
  have := Nat.totient_pos.2 (pos_of_mem_Dset hk)
  positivity

lemma inversion {q z k : ℕ} (hk : k ∈ Dset q z) :
    ∑ d ∈ Dset q z with k ∣ d, lam q z d / d = yw q z k := by
  calc ∑ d ∈ Dset q z with k ∣ d, lam q z d / d
      = ∑ d ∈ Dset q z with k ∣ d, ∑ e ∈ Dset q z with d ∣ e, (μ (e / d) : ℝ) * yw q z e := by
        apply sum_congr rfl
        intro d hd
        have hd0 : (d : ℝ) ≠ 0 := by
          have := pos_of_mem_Dset (mem_filter.1 hd).1
          positivity
        unfold lam
        exact mul_div_cancel_left₀ _ hd0
    _ = ∑ d ∈ Dset q z, ∑ e ∈ Dset q z,
          if (k ∣ d ∧ d ∣ e) then (μ (e / d) : ℝ) * yw q z e else 0 := by
        rw [sum_filter]
        apply sum_congr rfl
        intro d _
        rw [sum_filter]
        by_cases h : k ∣ d <;> simp [h]
    _ = ∑ e ∈ Dset q z, ∑ d ∈ Dset q z,
          if (k ∣ d ∧ d ∣ e) then (μ (e / d) : ℝ) * yw q z e else 0 := sum_comm
    _ = ∑ e ∈ Dset q z, yw q z e * ∑ d ∈ Dset q z with (k ∣ d ∧ d ∣ e), (μ (e / d) : ℝ) := by
        apply sum_congr rfl
        intro e _
        rw [mul_sum, sum_filter]
        apply sum_congr rfl
        intro d _
        split_ifs <;> ring
    _ = ∑ e ∈ Dset q z, yw q z e * (if e = k then 1 else 0) := by
        apply sum_congr rfl
        intro e he
        rw [inner_moebius hk he]
    _ = yw q z k := by
        simp [hk]

lemma lam_one {q z : ℕ} (hq : 2 ≤ q) (hz : 1 ≤ z) : lam q z 1 = 1 := by
  have hG : 0 < G q z := lt_of_lt_of_le one_pos (G_ge_one hq hz)
  have h : ∑ e ∈ Dset q z, (μ (e / 1) : ℝ) * yw q z e =
      (∑ e ∈ Dset q z, (μ e : ℝ) ^ 2 / (Nat.totient e : ℝ)) / G q z := by
    rw [sum_div]
    apply sum_congr rfl
    intro e he
    have h0 := totient_ne_zero_of_mem he
    have hG0 : G q z ≠ 0 := hG.ne'
    rw [Nat.div_one]
    unfold yw
    field_simp
  unfold lam
  rw [Nat.cast_one, one_mul, filter_true_of_mem (fun e _ => one_dvd e), h]
  exact div_self hG.ne'

lemma gcd_eq_sum {q z d e : ℕ} (hd : d ∈ Dset q z) (he : e ∈ Dset q z) :
    (Nat.gcd d e : ℝ) = ∑ k ∈ Dset q z, if (k ∣ d ∧ k ∣ e) then (Nat.totient k : ℝ) else 0 := by
  rw [← sum_filter]
  have hset : {k ∈ Dset q z | k ∣ d ∧ k ∣ e} = (Nat.gcd d e).divisors := by
    ext k
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left e (pos_of_mem_Dset hd)).ne'⟩
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨Dset_dvd hd h1, h1, h2⟩
  rw [hset, ← Nat.cast_sum, Nat.sum_totient]

lemma quad_form (q z : ℕ) (a : ℕ → ℝ) :
    ∑ d ∈ Dset q z, ∑ e ∈ Dset q z, a d * a e / (Nat.lcm d e : ℝ) =
      ∑ k ∈ Dset q z, (Nat.totient k : ℝ) * (∑ d ∈ Dset q z with k ∣ d, a d / d) ^ 2 := by
  calc ∑ d ∈ Dset q z, ∑ e ∈ Dset q z, a d * a e / (Nat.lcm d e : ℝ)
      = ∑ d ∈ Dset q z, ∑ e ∈ Dset q z, ∑ k ∈ Dset q z,
          if (k ∣ d ∧ k ∣ e) then (Nat.totient k : ℝ) * (a d / d * (a e / e)) else 0 := by
        apply sum_congr rfl
        intro d hd
        apply sum_congr rfl
        intro e he
        have hd0 : (d : ℝ) ≠ 0 := by
          have := pos_of_mem_Dset hd
          positivity
        have he0 : (e : ℝ) ≠ 0 := by
          have := pos_of_mem_Dset he
          positivity
        have hgl : (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) = d * e := by
          exact_mod_cast Nat.gcd_mul_lcm d e
        have hl0 : (Nat.lcm d e : ℝ) ≠ 0 := by
          intro h
          rw [h, mul_zero] at hgl
          exact mul_ne_zero hd0 he0 hgl.symm
        have step : a d * a e / (Nat.lcm d e : ℝ) = (a d / d * (a e / e)) * (Nat.gcd d e : ℝ) := by
          rw [eq_comm, div_mul_div_comm, div_mul_eq_mul_div,
            div_eq_div_iff (mul_ne_zero hd0 he0) hl0]
          linear_combination (a d * a e) * hgl
        rw [step, gcd_eq_sum hd he, mul_sum]
        apply sum_congr rfl
        intro k _
        split_ifs <;> ring
    _ = ∑ d ∈ Dset q z, ∑ k ∈ Dset q z, ∑ e ∈ Dset q z,
          if (k ∣ d ∧ k ∣ e) then (Nat.totient k : ℝ) * (a d / d * (a e / e)) else 0 :=
        sum_congr rfl (fun d _ => sum_comm)
    _ = ∑ k ∈ Dset q z, ∑ d ∈ Dset q z, ∑ e ∈ Dset q z,
          if (k ∣ d ∧ k ∣ e) then (Nat.totient k : ℝ) * (a d / d * (a e / e)) else 0 := sum_comm
    _ = ∑ k ∈ Dset q z, (Nat.totient k : ℝ) * (∑ d ∈ Dset q z with k ∣ d, a d / d) ^ 2 := by
        apply sum_congr rfl
        intro k _
        rw [sq, sum_filter, sum_mul_sum, mul_sum]
        apply sum_congr rfl
        intro d _
        rw [mul_sum]
        apply sum_congr rfl
        intro e _
        by_cases h1 : k ∣ d <;> by_cases h2 : k ∣ e <;> simp [h1, h2]

lemma quad_lam {q z : ℕ} (hq : 2 ≤ q) (hz : 1 ≤ z) :
    ∑ d ∈ Dset q z, ∑ e ∈ Dset q z, lam q z d * lam q z e / (Nat.lcm d e : ℝ) = 1 / G q z := by
  have hG : 0 < G q z := lt_of_lt_of_le one_pos (G_ge_one hq hz)
  have hG0 : G q z ≠ 0 := hG.ne'
  rw [quad_form]
  calc ∑ k ∈ Dset q z, (Nat.totient k : ℝ) * (∑ d ∈ Dset q z with k ∣ d, lam q z d / d) ^ 2
      = ∑ k ∈ Dset q z, ((μ k : ℝ) ^ 2 / (Nat.totient k : ℝ)) / G q z ^ 2 := by
        apply sum_congr rfl
        intro k hk
        rw [inversion hk]
        unfold yw
        have := totient_ne_zero_of_mem hk
        field_simp
    _ = G q z / G q z ^ 2 := by rw [← sum_div]; rfl
    _ = 1 / G q z := by rw [pow_two, div_mul_eq_div_div, div_self hG0]

lemma abs_yw_le {q z k : ℕ} (hq : 2 ≤ q) (hz : 1 ≤ z) (hk : k ∈ Dset q z) :
    |yw q z k| ≤ 1 := by
  have hG := G_ge_one hq hz
  have hφ : (1 : ℝ) ≤ Nat.totient k := Nat.one_le_cast.2 (Nat.totient_pos.2 (pos_of_mem_Dset hk))
  have hpos : (0 : ℝ) < Nat.totient k * G q z := mul_pos (by linarith) (by linarith)
  unfold yw
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  have hμ : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  nlinarith

lemma abs_lam_le {q z d : ℕ} (hq : 2 ≤ q) (hz : 1 ≤ z) (hd : d ∈ Dset q z) :
    |lam q z d| ≤ (z : ℝ) ^ 2 := by
  unfold lam
  have hdz : (d : ℝ) ≤ z := by exact_mod_cast le_of_mem_Dset hd
  have hS : |∑ e ∈ Dset q z with d ∣ e, (μ (e / d) : ℝ) * yw q z e| ≤ z := by
    calc _ ≤ ∑ e ∈ Dset q z with d ∣ e, |(μ (e / d) : ℝ) * yw q z e| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Dset q z with d ∣ e, (1 : ℝ) := by
          apply sum_le_sum
          intro e he
          rw [abs_mul]
          have h1 : |(μ (e / d) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have h2 := abs_yw_le hq hz (mem_filter.1 he).1
          nlinarith [abs_nonneg ((μ (e / d) : ℝ)), abs_nonneg (yw q z e)]
      _ = (#({e ∈ Dset q z | d ∣ e}) : ℝ) := by simp
      _ ≤ z := by
          have := (card_filter_le (Dset q z) (fun e => d ∣ e)).trans (card_Dset_le q z)
          exact_mod_cast this
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d), sq]
  exact mul_le_mul hdz hS (abs_nonneg _) (Nat.cast_nonneg z)

end Artin.BT3
