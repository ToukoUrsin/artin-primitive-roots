/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

/-!
# RECIP: Chebyshev-type bound for sum 1/q over primes in (sqrt N / log^3 N, sqrt N log N]

Dyadic blocks [Q, 2Q): sum 1/q <= theta(2Q)/(Q log Q) <= 2 log 4 / log Q (Chebyshev theta x <= log 4 * x).
-/

open Finset Filter

namespace Artin

lemma recip_block (Q : ℕ) (hQ : 2 ≤ Q) :
    ∑ q ∈ Ico Q (2 * Q), (if q.Prime then 1 / (q : ℝ) else 0) ≤
      2 * Real.log 4 / Real.log Q := by
  have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hterm : ∀ q ∈ Ico Q (2 * Q), (if q.Prime then 1 / (q : ℝ) else 0) ≤
      (if q.Prime then Real.log q else 0) / (Q * Real.log Q) := by
    intro q hq
    rw [mem_Ico] at hq
    have hqQ : (Q : ℝ) ≤ q := by exact_mod_cast hq.1
    split_ifs with hp
    · rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have h1 : Real.log Q ≤ Real.log q := Real.log_le_log hQpos hqQ
      nlinarith [mul_le_mul hqQ h1 hlogQ.le (by linarith : (0 : ℝ) ≤ q)]
    · simp
  have hsum : ∑ q ∈ Ico Q (2 * Q), (if q.Prime then Real.log q else 0) ≤
      Chebyshev.theta ((2 * Q : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, ← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      rw [mem_filter, mem_Ico] at hq
      rw [Nat.mem_primesLE]
      exact ⟨by omega, hq.2⟩
    · intro i _ _
      exact Real.log_natCast_nonneg i
  have htheta := Chebyshev.theta_le_log4_mul_x (x := ((2 * Q : ℕ) : ℝ)) (by positivity)
  calc ∑ q ∈ Ico Q (2 * Q), (if q.Prime then 1 / (q : ℝ) else 0)
      ≤ ∑ q ∈ Ico Q (2 * Q), (if q.Prime then Real.log q else 0) / (Q * Real.log Q) :=
        sum_le_sum hterm
    _ = (∑ q ∈ Ico Q (2 * Q), (if q.Prime then Real.log q else 0)) / (Q * Real.log Q) := by
        rw [sum_div]
    _ ≤ (Real.log 4 * ((2 * Q : ℕ) : ℝ)) / (Q * Real.log Q) := by
        gcongr; exact hsum.trans htheta
    _ = 2 * Real.log 4 / Real.log Q := by push_cast; field_simp

lemma recip_dyadic (a : ℕ) (ha : 2 ≤ a) (J : ℕ) :
    ∑ q ∈ Ico a (a * 2 ^ J), (if q.Prime then 1 / (q : ℝ) else 0) ≤
      J * (2 * Real.log 4 / Real.log a) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : a ≤ a * 2 ^ J := Nat.le_mul_of_pos_right a (by positivity)
    have h2 : a * 2 ^ J ≤ a * 2 ^ (J + 1) :=
      Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← sum_Ico_consecutive _ h1 h2]
    have hQ : 2 ≤ a * 2 ^ J := le_trans ha h1
    have heq : a * 2 ^ (J + 1) = 2 * (a * 2 ^ J) := by ring
    have hb := recip_block (a * 2 ^ J) hQ
    rw [← heq] at hb
    have hloga : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
    have hmono : 2 * Real.log 4 / Real.log ((a * 2 ^ J : ℕ) : ℝ) ≤
        2 * Real.log 4 / Real.log a := by
      apply div_le_div_of_nonneg_left (by positivity) hloga
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast h1)
    have hc : ((J + 1 : ℕ) : ℝ) = J + 1 := by push_cast; ring
    rw [hc, add_mul, one_mul]
    linarith

theorem primeRecipWindow : PrimeRecipWindow := by
  unfold PrimeRecipWindow
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have e1 : ∀ᶠ x : ℝ in atTop, 8 * Real.log 2 ≤ x := eventually_ge_atTop _
  have e2 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x / 24 := by
    have := Real.isLittleO_log_id_atTop.bound (c := 1 / 24) (by norm_num)
    filter_upwards [this, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    simp only [Real.norm_eq_abs, id] at hx
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
    linarith [le_abs_self (Real.log x)]
  have e3 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hL.eventually (e1.and (e2.and e3)))
  refine ⟨104 * Real.log 4, N₀, fun N hN => ?_⟩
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
  set A := √(N : ℝ) / L ^ 3 with hA
  have hApos : 0 < A := div_pos hsqrt (pow_pos hLpos 3)
  have hlogA2 : Real.log (A / 2) = L / 2 - 3 * Real.log L - Real.log 2 := by
    rw [hA, Real.log_div hApos.ne' (by norm_num), Real.log_div hsqrt.ne' (pow_pos hLpos 3).ne',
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
  set J := ⌈6 * Real.log L / Real.log 2⌉₊ with hJ
  have hJ1 : 6 * Real.log L / Real.log 2 ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) < 6 * Real.log L / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) (by linarith))
  have hJ13 : (J : ℝ) ≤ 13 * Real.log L := by
    have : 6 * Real.log L / Real.log 2 ≤ 12 * Real.log L := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hlog2.le (by linarith : (0 : ℝ) ≤ Real.log L)]
    linarith
  have hpow : 2 * L ^ 4 ≤ (2 : ℝ) ^ J := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have : 6 * Real.log L ≤ J * Real.log 2 := by rwa [div_le_iff₀ (by linarith)] at hJ1
    push_cast
    linarith
  have hB : √(N : ℝ) * L < ((a * 2 ^ J : ℕ) : ℝ) := by
    push_cast
    have h1 : √(N : ℝ) * L = A / 2 * (2 * L ^ 4) := by rw [hA]; field_simp
    rw [h1]
    calc A / 2 * (2 * L ^ 4) ≤ A / 2 * 2 ^ J := mul_le_mul_of_nonneg_left hpow (by linarith)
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
      _ ≤ (13 * Real.log L) * (2 * Real.log 4 / (L / 4)) := by
          apply mul_le_mul hJ13 _ (div_pos (by positivity) hlogapos).le (by linarith)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hloga
      _ = 104 * Real.log 4 * Real.log L / L := by field_simp; ring

end Artin

#print axioms Artin.primeRecipWindow
