/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

/-!
# KSIEVE: the index sieve for a fixed a (KummerSieve)
-/

open Finset

namespace Artin

noncomputable section
open scoped Classical

theorem KSIEVE_count_eq (hIL : IndexLemmas) (a : ℤ) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime)
    (N : ℕ) :
    #{p ∈ N.primesBelow | ∀ q ∈ T, q ∣ index a p} =
      kummerCount a (∏ q ∈ T, q) N + #{p ∈ N.primesBelow | ((p : ℕ) : ℤ) ∣ a} := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := {p ∈ N.primesBelow | ∀ q ∈ T, q ∣ index a p}) (fun p : ℕ => ((p : ℕ) : ℤ) ∣ a)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have e1 : {p ∈ N.primesBelow | (∀ q ∈ T, q ∣ index a p) ∧ ((p : ℕ) : ℤ) ∣ a} =
      {p ∈ N.primesBelow | ((p : ℕ) : ℤ) ∣ a} := by
    apply Finset.filter_congr
    intro p hp
    exact ⟨fun h => h.2, fun hD => ⟨fun q _ => by
      rw [hIL.2.2.2 a p (Nat.prime_of_mem_primesBelow hp) hD]; exact dvd_zero q, hD⟩⟩
  have e2 : {p ∈ N.primesBelow | (∀ q ∈ T, q ∣ index a p) ∧ ¬ ((p : ℕ) : ℤ) ∣ a} =
      {p ∈ N.primesBelow | ¬ ((p : ℕ) : ℤ) ∣ a ∧ (∏ q ∈ T, q) ∣ p - 1 ∧
        (a : ZMod p) ^ ((p - 1) / (∏ q ∈ T, q)) = 1} := by
    apply Finset.filter_congr
    intro p hp
    have hpp := Nat.prime_of_mem_primesBelow hp
    constructor
    · rintro ⟨hQ, hD⟩
      exact ⟨hD, (hIL.2.2.1 a p _ hpp hD).1
        (Finset.prod_primes_dvd _ (fun q hq => (hT q hq).prime) hQ)⟩
    · rintro ⟨hD, hK⟩
      exact ⟨fun q hq => dvd_trans (Finset.dvd_prod_of_mem (fun q => q) hq)
        ((hIL.2.2.1 a p _ hpp hD).2 hK), hD⟩
  rw [e1, e2] at hsplit
  unfold kummerCount
  omega

theorem KSIEVE_sqfree (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) : Squarefree (∏ q ∈ T, q) := by
  revert hT
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | @insert q T hq ih =>
    intro hT
    rw [Finset.prod_insert hq]
    have hqp : q.Prime := hT q (Finset.mem_insert_self q T)
    have hT' : ∀ r ∈ T, r.Prime := fun r hr => hT r (Finset.mem_insert_of_mem hr)
    rw [Nat.squarefree_mul_iff]
    refine ⟨?_, hqp.squarefree, ih hT'⟩
    apply Nat.Coprime.prod_right
    intro r hr
    exact (Nat.coprime_primes hqp (hT' r hr)).2 (fun h => hq (h ▸ hr))

theorem KSIEVE_kw_nonneg (h : ℕ) (s : ℤ) (k : ℕ) : 0 ≤ kummerWeight h s k := by
  unfold kummerWeight
  split_ifs <;> positivity

theorem KSIEVE_kw_one (h : ℕ) (s : ℤ) : kummerWeight h s 1 = 1 := by
  simp [kummerWeight, entangled]

theorem KSIEVE_kw_prime_le (h : ℕ) (s : ℤ) (q : ℕ) (hq : q.Prime) (hh : h ≠ 0) :
    kummerWeight h s q ≤ 4 * (h : ℝ) * ((q : ℝ) ^ 2)⁻¹ := by
  unfold kummerWeight
  rw [Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hg : (Nat.gcd q h : ℝ) ≤ h := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hh) (Nat.gcd_dvd_right q h)
  have hε : (if entangled s q then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
  have hε0 : 0 ≤ (if entangled s q then (2 : ℝ) else 1) := by split_ifs <;> norm_num
  have hpos : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  rw [div_le_iff₀ hpos]
  have key : 4 * (h : ℝ) * ((q : ℝ) ^ 2)⁻¹ * ((q : ℝ) * ((q : ℝ) - 1)) =
      4 * (h : ℝ) * (((q : ℝ) - 1) / q) := by
    field_simp
  rw [key]
  have h12 : (1 : ℝ) / 2 ≤ ((q : ℝ) - 1) / q := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have t1 := mul_le_mul hg hε hε0 hh0
  have t2 := mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ 4 * h)
  linarith

theorem KSIEVE_real (X Pk P1 A π w li L M C₀ m : ℝ) (hX : X = Pk + A) (hπ : π = P1 + A)
    (hA0 : 0 ≤ A) (hAm : A ≤ m) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hk : |Pk - li * w| ≤ C₀ * L) (h1 : |P1 - li| ≤ C₀ * M) (hML : M ≤ L) (hM : 1 / 2 ≤ M) :
    |X - w * π| ≤ (2 * |C₀| + 2 * m) * L := by
  have e : X - w * π = (Pk - li * w) + (-(w * (P1 - li))) + (1 - w) * A := by
    rw [hX, hπ]; ring
  rw [e]
  have hM0 : 0 ≤ M := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hm0 : 0 ≤ m := le_trans hA0 hAm
  have hC1 : C₀ * L ≤ |C₀| * L := mul_le_mul_of_nonneg_right (le_abs_self _) hL0
  have hC2 : C₀ * M ≤ |C₀| * L :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hM0)
      (mul_le_mul_of_nonneg_left hML (abs_nonneg _))
  have t2 : |-(w * (P1 - li))| ≤ |P1 - li| := by
    rw [abs_neg, abs_mul, abs_of_nonneg hw0]
    exact mul_le_of_le_one_left (abs_nonneg _) hw1
  have t3 : |(1 - w) * A| ≤ m := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - w), abs_of_nonneg hA0]
    nlinarith
  have t4 : m ≤ 2 * m * L := by nlinarith
  calc |(Pk - li * w) + (-(w * (P1 - li))) + (1 - w) * A|
      ≤ |(Pk - li * w) + (-(w * (P1 - li)))| + |(1 - w) * A| := abs_add_le _ _
    _ ≤ |Pk - li * w| + |-(w * (P1 - li))| + |(1 - w) * A| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (2 * |C₀| + 2 * m) * L := by nlinarith

theorem kummerSieve : KummerSieve := by
  intro hIL hOB a h s ha hh hK hw
  obtain ⟨c, hc⟩ := hOB a ha
  obtain ⟨C₀, hC₀⟩ := hK
  have hx : 2 ≤ a.natAbs := by
    have : (2 : ℤ) ≤ (a.natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact ha
    exact_mod_cast this
  have hndvd : ∀ p : ℕ, a.natAbs < p → ¬ ((p : ℕ) : ℤ) ∣ a := by
    intro p hp hd
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp hd)
    omega
  set m : ℝ := (a.natAbs.primeFactors.card : ℝ) with hm
  have hA : ∀ N : ℕ, (#{p ∈ N.primesBelow | ((p : ℕ) : ℤ) ∣ a} : ℝ) ≤ m := by
    intro N
    rw [hm]
    exact_mod_cast Finset.card_le_card (fun p hp => by
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesBelow hp.1,
        Int.natCast_dvd.mp hp.2, by omega⟩)
  have hn1 : (Module.finrank ℚ (KummerField a 1) : ℝ) = 1 := by
    have := hw 1 squarefree_one
    rw [KSIEVE_kw_one] at this
    exact inv_eq_one.mp this
  refine ⟨{ i := index a, B := a.natAbs, w := fun T => kummerWeight h s (∏ q ∈ T, q),
            C := 2 * |C₀| + 2 * m, c := c,
            i_dvd := ?i_dvd, count := ?count, summable := ?summable, ord := ?ord }, rfl, rfl⟩
  case i_dvd =>
    exact fun p hp hB => hIL.2.1 a p hp (hndvd p hB)
  case ord =>
    intro z N
    refine le_trans ?_ (hc z N)
    exact_mod_cast Finset.card_le_card (fun p hp => by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hndvd p hp.2.1, hp.2.2⟩)
  case summable =>
    have hs : Summable fun q : Nat.Primes => 4 * (h : ℝ) * ((q : ℕ) : ℝ) ^ (-2 : ℝ) :=
      (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hs
    · simp only [Finset.prod_singleton]
      exact KSIEVE_kw_nonneg _ _ _
    · simp only [Finset.prod_singleton]
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
      exact KSIEVE_kw_prime_le h s q q.2 hh
  case count =>
    intro T hT N hN
    have hX := KSIEVE_count_eq hIL a T hT N
    have hE := KSIEVE_count_eq hIL a ∅ (by simp) N
    have hE' : #{p ∈ N.primesBelow | ∀ q ∈ (∅ : Finset ℕ), q ∣ index a p} = #N.primesBelow := by
      congr 1
      apply Finset.filter_true_of_mem
      intro p _ q hq
      simp at hq
    rw [hE', Finset.prod_empty] at hE
    have hsq := KSIEVE_sqfree T hT
    have hlog : ∑ q ∈ T, Real.log q = Real.log ((∏ q ∈ T, q : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro q hq
      exact_mod_cast (hT q hq).ne_zero
    have hKk := hC₀ _ hsq N hN
    have hK1 := hC₀ 1 squarefree_one N hN
    rw [hn1, div_one, Nat.cast_one, Real.log_one, add_zero, mul_assoc] at hK1
    have hwk := hw _ hsq
    have hnk : (1 : ℝ) ≤ (Module.finrank ℚ (KummerField a (∏ q ∈ T, q)) : ℝ) :=
      Nat.one_le_cast.mpr Module.finrank_pos
    rw [div_eq_mul_inv, hwk, mul_assoc] at hKk
    have hw1 : kummerWeight h s (∏ q ∈ T, q) ≤ 1 := by
      rw [← hwk]; exact inv_le_one_of_one_le₀ hnk
    have hs1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hl : (1 : ℝ) / 2 ≤ Real.log N :=
      le_trans (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2)
        (Real.log_le_log (by norm_num) h2N)
    have hM : (1 : ℝ) / 2 ≤ √(N : ℝ) * Real.log N := by
      have := mul_le_mul hs1 hl (by norm_num) (Real.sqrt_nonneg _)
      linarith
    have hML : √(N : ℝ) * Real.log N ≤
        √(N : ℝ) * (Real.log N + Real.log ((∏ q ∈ T, q : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_natCast_nonneg (∏ q ∈ T, q)])
        (Real.sqrt_nonneg _)
    rw [hlog, mul_assoc, ← Nat.primesBelow_card_eq_primeCounting']
    exact KSIEVE_real _ _ _ _ _ _ (li N) _ _ C₀ m (by exact_mod_cast hX) (by exact_mod_cast hE)
      (Nat.cast_nonneg _) (hA N) (KSIEVE_kw_nonneg _ _ _) hw1 hKk hK1 hML hM

end

end Artin

#print axioms Artin.kummerSieve
