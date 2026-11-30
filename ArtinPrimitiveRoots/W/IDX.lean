/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

/-! Elementary facts on `Artin.index` and the translation of the density statement. -/

open Filter Finset
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace Artin

open scoped Classical

lemma orderOf_dvd_sub_one {a : ℤ} {p : ℕ} (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) :
    orderOf (a : ZMod p) ∣ p - 1 := by
  haveI := Fact.mk hp
  apply orderOf_dvd_of_pow_eq_one
  apply ZMod.pow_card_sub_one_eq_one
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma orderOf_pos_of_not_dvd {a : ℤ} {p : ℕ} (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) :
    0 < orderOf (a : ZMod p) :=
  Nat.pos_of_dvd_of_pos (orderOf_dvd_sub_one hp ha) (Nat.sub_pos_of_lt hp.one_lt)

lemma orderOf_eq_zero_of_dvd {a : ℤ} {p : ℕ} (hp : p.Prime) (ha : (p : ℤ) ∣ a) :
    orderOf (a : ZMod p) = 0 := by
  haveI := Fact.mk hp
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha, orderOf_eq_zero_iff']
  intro n hn
  rw [zero_pow hn.ne']
  exact zero_ne_one

/-- `p - 1 = ord_p(a) * index a p` when `p ∤ a`. -/
lemma sub_one_eq_orderOf_mul_index {a : ℤ} {p : ℕ} (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) :
    p - 1 = orderOf (a : ZMod p) * index a p := by
  unfold index
  exact (Nat.mul_div_cancel' (orderOf_dvd_sub_one hp ha)).symm

lemma index_eq_zero_of_dvd {a : ℤ} {p : ℕ} (hp : p.Prime) (ha : (p : ℤ) ∣ a) :
    index a p = 0 := by
  simp [index, orderOf_eq_zero_of_dvd hp ha]

lemma index_dvd_sub_one {a : ℤ} {p : ℕ} (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) :
    index a p ∣ p - 1 :=
  Dvd.intro_left _ (sub_one_eq_orderOf_mul_index hp ha).symm

theorem index_eq_one_iff (a : ℤ) (p : ℕ) (hp : p.Prime) :
    index a p = 1 ↔ orderOf (a : ZMod p) = p - 1 := by
  by_cases ha : (p : ℤ) ∣ a
  · rw [index_eq_zero_of_dvd hp ha, orderOf_eq_zero_of_dvd hp ha]
    have := hp.two_le
    constructor <;> intro h <;> omega
  · have hm := sub_one_eq_orderOf_mul_index hp ha
    constructor
    · intro h
      rw [h, mul_one] at hm
      exact hm.symm
    · intro h
      rw [h] at hm
      have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      exact Nat.eq_of_mul_eq_mul_left hp1 (hm.symm.trans (mul_one _).symm)

lemma dvd_iff_aux (k d m : ℕ) (hd : 0 < d) : k ∣ m ↔ k ∣ d * m ∧ d ∣ d * m / k := by
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨⟨d * j, by ring⟩, ?_⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · rw [show d * (k * j) = k * (d * j) by ring, Nat.mul_div_cancel_left _ hk]
      exact dvd_mul_right d j
  · rintro ⟨⟨t, ht⟩, ⟨s, hs⟩⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp at ht
      rcases ht with h | h
      · omega
      · simp [h]
    · rw [ht, Nat.mul_div_cancel_left _ hk] at hs
      refine ⟨s, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hd
      rw [ht, hs]
      ring

theorem dvd_index_iff (a : ℤ) (p k : ℕ) (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) :
    k ∣ index a p ↔ k ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / k) = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, sub_one_eq_orderOf_mul_index hp ha]
  exact dvd_iff_aux k _ _ (orderOf_pos_of_not_dvd hp ha)

theorem indexLemmas : IndexLemmas :=
  ⟨index_eq_one_iff, fun _ _ hp ha => index_dvd_sub_one hp ha, dvd_index_iff,
    fun _ _ hp ha => index_eq_zero_of_dvd hp ha⟩

theorem densityTranslation : DensityTranslation := by
  intro a D
  unfold Set.HasDensity
  refine tendsto_congr (fun N => ?_)
  simp only [Set.partialDensity]
  have h1 : ({p | p.Prime} ∩ Set.Iio N : Set ℕ) = ↑N.primesBelow := by
    ext p
    simp [Nat.mem_primesBelow, and_comm]
  rw [h1, Set.ncard_coe_finset, Nat.primesBelow_card_eq_primeCounting']
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Iio, coe_filter, Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨⟨hp, ho⟩, -⟩, hN⟩
    exact ⟨⟨hN, hp⟩, (index_eq_one_iff a p hp).2 ho⟩
  · rintro ⟨⟨hN, hp⟩, hi⟩
    exact ⟨⟨⟨hp, (index_eq_one_iff a p hp).1 hi⟩, hp⟩, hN⟩

/-! ## Sanity checks -/

lemma orderOf_two_zmod7 : orderOf (2 : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by first | decide | decide +kernel, fun m hm h0 => ?_⟩
  interval_cases m <;> first | decide | decide +kernel

lemma orderOf_three_zmod7 : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by first | decide | decide +kernel, fun m hm h0 => ?_⟩
  interval_cases m <;> first | decide | decide +kernel

/-- `2` has order `3` mod `7`, so index `2`. -/
example : index 2 7 = 2 := by
  unfold index
  rw [Int.cast_ofNat, orderOf_two_zmod7]

/-- `3` is a primitive root mod `7`. -/
example : index 3 7 = 1 := by
  unfold index
  rw [Int.cast_ofNat, orderOf_three_zmod7]

example : index 5 5 = 0 := index_eq_zero_of_dvd (by norm_num) (by norm_num)

example (p : ℕ) : index 1 p = p - 1 := by simp [index]

example : index 3 7 = 1 ∧ index 2 7 ≠ 1 := by
  refine ⟨?_, ?_⟩ <;> unfold index <;>
    simp only [Int.cast_ofNat, orderOf_two_zmod7, orderOf_three_zmod7] <;> decide

end Artin

#print axioms Artin.indexLemmas
#print axioms Artin.densityTranslation
