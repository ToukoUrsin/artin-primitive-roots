/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.W.RECIP
import ArtinPrimitiveRoots.W.MID

/-!
# MID2: Hooley's middle range (√N/log⁵N, √N log N] from weak Brun–Titchmarsh

`primeRecipWindow2`: ∑ 1/q over primes in the wider window ≤ C log log N / log N (dyadic blocks,
reusing `recip_block`/`recip_dyadic` from W/RECIP); then the union bound of W/MID.
-/

open Filter Finset
open scoped Topology

namespace Artin

open scoped Classical

theorem primeRecipWindow2 : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∑ q ∈ {q ∈ N.primesBelow | √(N : ℝ) / Real.log N ^ 5 < ((q : ℕ) : ℝ) ∧ ((q : ℕ) : ℝ) ≤ √(N : ℝ) * Real.log N},
      (1 / (q : ℝ)) ≤ C * Real.log (Real.log N) / Real.log N := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e1 : ∀ᶠ x : ℝ in atTop, 24 * Real.log 2 ≤ x := eventually_ge_atTop _
  have e2 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x / 24 := by
    have := Real.isLittleO_log_id_atTop.bound (c := 1 / 24) (by norm_num)
    filter_upwards [this, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    simp only [Real.norm_eq_abs, id] at hx
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
    linarith [le_abs_self (Real.log x)]
  have e3 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hL.eventually (e1.and (e2.and e3)))
  refine ⟨136 * Real.log 4, N₀, fun N hN => ?_⟩
  have hc := hN₀ N hN
  obtain ⟨c1, c2, c3⟩ := hc
  set L := Real.log (N : ℝ) with hLdef
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hLdef; linarith
    · exact_mod_cast h
  have hsqrt : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
  set A := √(N : ℝ) / L ^ 5 with hA
  have hApos : 0 < A := div_pos hsqrt (pow_pos hLpos 5)
  have hlogA2 : Real.log (A / 2) = L / 2 - 5 * Real.log L - Real.log 2 := by
    rw [hA, Real.log_div hApos.ne' (by norm_num), Real.log_div hsqrt.ne' (pow_pos hLpos 5).ne',
      Real.log_sqrt hNpos.le, Real.log_pow, ← hLdef]
    push_cast; ring
  have hlogA2' : L / 4 ≤ Real.log (A / 2) := by rw [hlogA2]; linarith
  have hA4 : 4 ≤ A := by
    have h1 : Real.log 2 ≤ Real.log (A / 2) := by linarith
    have := (Real.log_le_log_iff (by norm_num) (by positivity)).mp h1
    linarith
  set a := ⌊A⌋₊ with ha
  have ha4 : 4 ≤ a := Nat.le_floor (by exact_mod_cast hA4)
  have haA : (a : ℝ) ≤ A := Nat.floor_le hApos.le
  have haA2 : A / 2 < a := by
    have := Nat.lt_floor_add_one A
    linarith
  have hloga : L / 4 ≤ Real.log a := hlogA2'.trans (Real.log_le_log (by positivity) haA2.le)
  have hlogapos : 0 < Real.log a := by linarith
  set J := ⌈8 * Real.log L / Real.log 2⌉₊ with hJ
  have hJ1 : 8 * Real.log L / Real.log 2 ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) < 8 * Real.log L / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) (by linarith))
  have hJ13 : (J : ℝ) ≤ 17 * Real.log L := by
    have : 8 * Real.log L / Real.log 2 ≤ 16 * Real.log L := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hlog2.le (by linarith : (0 : ℝ) ≤ Real.log L)]
    linarith
  have hpow : 2 * L ^ 6 ≤ (2 : ℝ) ^ J := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have : 8 * Real.log L ≤ J * Real.log 2 := by rwa [div_le_iff₀ (by linarith)] at hJ1
    push_cast
    linarith
  have hB : √(N : ℝ) * L < ((a * 2 ^ J : ℕ) : ℝ) := by
    push_cast
    have h1 : √(N : ℝ) * L = A / 2 * (2 * L ^ 6) := by
      rw [hA]; field_simp
    rw [h1]
    calc A / 2 * (2 * L ^ 6) ≤ A / 2 * 2 ^ J := mul_le_mul_of_nonneg_left hpow (by linarith)
      _ < a * 2 ^ J := mul_lt_mul_of_pos_right haA2 (by positivity)
  refine le_trans (b := ∑ q ∈ Ico a (a * 2 ^ J), (if q.Prime then 1 / (q : ℝ) else 0)) ?_ ?_
  · rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      rw [mem_filter] at hq ⊢
      obtain ⟨hqN, hq1, hq2⟩ := hq
      refine ⟨mem_Ico.mpr ⟨?_, ?_⟩, Nat.prime_of_mem_primesBelow hqN⟩
      · have : (a : ℝ) < q := lt_of_le_of_lt haA hq1
        exact_mod_cast this.le
      · have : (q : ℝ) < ((a * 2 ^ J : ℕ) : ℝ) := lt_of_le_of_lt hq2 hB
        exact_mod_cast this
    · intro i _ _; positivity
  · calc ∑ q ∈ Ico a (a * 2 ^ J), (if q.Prime then 1 / (q : ℝ) else 0)
          ≤ J * (2 * Real.log 4 / Real.log a) := recip_dyadic a (by omega) J
      _ ≤ (17 * Real.log L) * (2 * Real.log 4 / (L / 4)) := by
          apply mul_le_mul hJ13 _ (div_pos (by positivity) hlogapos).le (by linarith)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hloga
      _ = 136 * Real.log 4 * Real.log L / L := by
          first | (field_simp; done) | (field_simp; ring)


theorem middleFromBT2 : MiddleFromBT2 := by
  unfold MiddleFromBT2 MiddleRangeSmall2 WeakBrunTitchmarsh
  rintro ⟨C, N₀, hC⟩
  obtain ⟨C', N₁, hC'⟩ := primeRecipWindow2
  have hbound : ∀ᶠ N : ℕ in atTop,
      (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ √(N : ℝ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ √(N : ℝ) * Real.log N ∧ q ∣ p - 1} : ℝ) / (Nat.primeCounting' N : ℝ) ≤
        2 * max C 0 * max C' 0 / Real.log 2 *
          (Real.log (Real.log N) / Real.log N ^ (1 / 4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop N₁, eventually_ge_atTop 5]
      with N hN₀ hN₁ hN5
    have hN : (5 : ℝ) ≤ N := by exact_mod_cast hN5
    have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
    have hL1 : 1 ≤ Real.log N := by
      have h := Real.exp_one_lt_d9
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hLL : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hL1
    have hL4 : 0 < Real.log N ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hA1 : (#{p ∈ N.primesBelow | ∃ q : ℕ, q.Prime ∧ √(N : ℝ) / Real.log N ^ 5 < q ∧
        (q : ℝ) ≤ √(N : ℝ) * Real.log N ∧ q ∣ p - 1} : ℝ) ≤
        max C 0 * N / Real.log N ^ (1 / 4 : ℝ) *
          ∑ q ∈ {q ∈ N.primesBelow | √(N : ℝ) / Real.log N ^ 5 < ((q : ℕ) : ℝ) ∧
            ((q : ℕ) : ℝ) ≤ √(N : ℝ) * Real.log N}, (1 / (q : ℝ)) := by
      refine (mid_card_le N _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      simp only [mem_filter] at hq
      have hqp := Nat.prime_of_mem_primesBelow hq.1
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      refine (hC N hN₀ q hqp hq.2.2).trans ?_
      rw [div_mul_div_comm, mul_one, mul_comm (Real.log (N : ℝ) ^ (1 / 4 : ℝ))]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) (mul_pos hq0 hL4).le
    have hS := (hC' N hN₁).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C' 0) hLL) hLpos.le)
    exact mid_arith (Nat.cast_nonneg _) (le_max_right _ _) (by linarith) hLpos
      hL4 hA1 hS (mid_pi_lower N hN5)
  have hlim : Tendsto (fun N : ℕ => 2 * max C 0 * max C' 0 / Real.log 2 *
      (Real.log (Real.log N) / Real.log N ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have := (h1.comp h2).const_mul (2 * max C 0 * max C' 0 / Real.log 2)
    rw [mul_zero] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbound


end Artin

#print axioms Artin.middleFromBT2
