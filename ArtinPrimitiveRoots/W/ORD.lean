/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

/-!
# Hooley's order trick (`OrderBound`)

If `p ∤ a` and `p - 1 ≤ z * index a p` then `m := ord_p(a) ≤ z` and `p ∣ a^m - 1 ≠ 0`.
A nonzero `n` has at most `log₂ n` prime factors, so the count is `≤ ∑_{m ≤ z} 2|a| m ≤ 2|a| z²`.
-/

open Finset

namespace Artin

open scoped Classical

/-- `2 ^ ω(n) ≤ n` for `n ≠ 0`. -/
lemma ORD_two_pow_card_primeFactors_le {n : ℕ} (hn : n ≠ 0) : 2 ^ n.primeFactors.card ≤ n := by
  calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

/-- For `|a| ≥ 2`, `m ≥ 1`: `a ^ m - 1 ≠ 0` and it has at most `2 |a| m` prime factors. -/
lemma ORD_pow_sub_one (a : ℤ) (ha : 2 ≤ a.natAbs) (m : ℕ) (hm : 1 ≤ m) :
    a ^ m - 1 ≠ 0 ∧ (a ^ m - 1).natAbs.primeFactors.card ≤ 2 * a.natAbs * m := by
  obtain ⟨x, hx⟩ : ∃ x, a.natAbs = x := ⟨_, rfl⟩
  rw [hx]
  rw [hx] at ha
  have hxm : x ≤ x ^ m := Nat.le_self_pow (by omega) x
  have hne : a ^ m - 1 ≠ 0 := by
    intro h
    have h1 : a ^ m = 1 := by linarith
    have h2 := congrArg Int.natAbs h1
    rw [Int.natAbs_pow, hx, Int.natAbs_one] at h2
    omega
  refine ⟨hne, ?_⟩
  set k := (a ^ m - 1).natAbs.primeFactors.card
  have h1 : (a ^ m - 1).natAbs ≤ x ^ m + 1 := by
    calc (a ^ m - 1).natAbs = (a ^ m + (-1)).natAbs := by rw [sub_eq_add_neg]
      _ ≤ (a ^ m).natAbs + (-1 : ℤ).natAbs := Int.natAbs_add_le _ _
      _ = x ^ m + 1 := by rw [Int.natAbs_pow, hx]; rfl
  have h2 : x ^ m + 1 ≤ x ^ (m + 1) := by
    have hp : 1 ≤ x ^ m := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; nlinarith
  have h3 : x ^ (m + 1) ≤ 2 ^ (x * (m + 1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have h4 : 2 ^ k ≤ 2 ^ (x * (m + 1)) :=
    (ORD_two_pow_card_primeFactors_le (Int.natAbs_ne_zero.2 hne)).trans (h1.trans (h2.trans h3))
  have h5 : k ≤ x * (m + 1) := (Nat.pow_le_pow_iff_right (by norm_num)).1 h4
  nlinarith

theorem orderBound : OrderBound := by
  intro a ha
  have hx : 2 ≤ a.natAbs := by
    have : (2 : ℤ) ≤ (a.natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact ha
    exact_mod_cast this
  refine ⟨2 * (a.natAbs : ℝ), fun z N => ?_⟩
  set T : Finset ℕ := (Finset.Icc 1 z).biUnion (fun m => (a ^ m - 1).natAbs.primeFactors) with hT
  have hTcard : T.card ≤ z * z * (2 * a.natAbs) := by
    refine card_biUnion_le.trans ?_
    calc ∑ m ∈ Finset.Icc 1 z, ((a ^ m - 1).natAbs.primeFactors).card
        ≤ ∑ m ∈ Finset.Icc 1 z, 2 * a.natAbs * z := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          exact (ORD_pow_sub_one a hx m hm.1).2.trans (Nat.mul_le_mul_left _ hm.2)
      _ = z * z * (2 * a.natAbs) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]; ring
  refine le_trans (b := ((T.card : ℕ) : ℝ)) (Nat.cast_le.2 (card_le_card fun p hp => ?_)) ?_
  · rw [Finset.mem_filter] at hp
    obtain ⟨hpN, hpa, hle⟩ := hp
    have hpp : p.Prime := Nat.prime_of_mem_primesBelow hpN
    have := Fact.mk hpp
    have ha0 : (a : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hdvd : orderOf (a : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one ha0
    have hp2 := hpp.two_le
    have hopos : 0 < orderOf (a : ZMod p) := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hidx : index a p * orderOf (a : ZMod p) = p - 1 := Nat.div_mul_cancel hdvd
    have hipos : 0 < index a p := by
      rcases Nat.eq_zero_or_pos (index a p) with h | h
      · rw [h, zero_mul] at hidx; omega
      · exact h
    have hoz : orderOf (a : ZMod p) ≤ z := by
      have : index a p * orderOf (a : ZMod p) ≤ index a p * z :=
        calc index a p * orderOf (a : ZMod p) = p - 1 := hidx
          _ ≤ z * index a p := hle
          _ = index a p * z := mul_comm _ _
      exact Nat.le_of_mul_le_mul_left this hipos
    have hpow : (a : ZMod p) ^ orderOf (a : ZMod p) = 1 := pow_orderOf_eq_one _
    have hdvd' : ((p : ℕ) : ℤ) ∣ a ^ orderOf (a : ZMod p) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hpow, sub_self]
    have hdvd'' : p ∣ (a ^ orderOf (a : ZMod p) - 1).natAbs := Int.ofNat_dvd_left.1 hdvd'
    rw [hT, Finset.mem_biUnion]
    exact ⟨orderOf (a : ZMod p), Finset.mem_Icc.2 ⟨hopos, hoz⟩,
      Nat.mem_primeFactors.2 ⟨hpp, hdvd'', Int.natAbs_ne_zero.2 (ORD_pow_sub_one a hx _ hopos).1⟩⟩
  · have h1 : ((T.card : ℕ) : ℝ) ≤ ((z * z * (2 * a.natAbs) : ℕ) : ℝ) := by exact_mod_cast hTcard
    push_cast at h1
    have h0 : (0 : ℝ) ≤ a.natAbs := Nat.cast_nonneg _
    have hz : (0 : ℝ) ≤ z := Nat.cast_nonneg _
    nlinarith

#print axioms Artin.orderBound

end Artin
