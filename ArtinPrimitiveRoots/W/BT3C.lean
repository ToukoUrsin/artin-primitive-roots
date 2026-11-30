/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import ArtinPrimitiveRoots.W.BT3A

/-!
# BT3C: counting in progressions and the Selberg sieve inequality
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Artin.BT3

lemma exists_residue (q L : ℕ) (hL : 0 < L) (hc : Nat.Coprime q L) :
    ∃ v : ℕ, ∀ m : ℕ, L ∣ 1 + q * m ↔ m ≡ v [MOD L] := by
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u : (ZMod L)ˣ, (u : ZMod L) = q :=
    ⟨ZMod.unitOfCoprime q hc, ZMod.coe_unitOfCoprime q hc⟩
  have hinv : ((u⁻¹ : (ZMod L)ˣ) : ZMod L) * (u : ZMod L) = 1 := Units.inv_mul u
  refine ⟨(-((u⁻¹ : (ZMod L)ˣ) : ZMod L)).val, fun m => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  push_cast
  rw [← hu]
  constructor
  · intro h
    linear_combination ((u⁻¹ : (ZMod L)ˣ) : ZMod L) * h - (m : ZMod L) * hinv
  · intro h
    linear_combination (u : ZMod L) * h - hinv

lemma floor_diff (x y : ℚ) (c : ℕ) (hc : (c : ℤ) = max (⌊x⌋ - ⌊y⌋) 0) (hxy : 0 ≤ x - y) :
    |(c : ℝ) - ((x - y : ℚ) : ℝ)| ≤ 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  have hge : 0 ≤ ⌊x⌋ - ⌊y⌋ := by
    have : ((-1 : ℤ) : ℚ) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) := by
      push_cast
      linarith
    have : (-1 : ℤ) < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast this
    omega
  rw [max_eq_left hge] at hc
  have hcR : (c : ℝ) = ((⌊x⌋ : ℤ) : ℝ) - ((⌊y⌋ : ℤ) : ℝ) := by
    have : ((c : ℤ) : ℝ) = ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by rw [hc]
    push_cast at this
    exact this
  have r1 : ((⌊x⌋ : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h1
  have r2 : (x : ℝ) < ((⌊x⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast h2
  have r3 : ((⌊y⌋ : ℤ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast h3
  have r4 : (y : ℝ) < ((⌊y⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast h4
  rw [abs_le]
  push_cast
  constructor <;> linarith

lemma count_approx (q L M : ℕ) (hL : 0 < L) (hc : Nat.Coprime q L) :
    |(#{m ∈ Icc 1 M | L ∣ 1 + q * m} : ℝ) - (M : ℝ) / L| ≤ 1 := by
  obtain ⟨v, hv⟩ := exists_residue q L hL hc
  have hset : {m ∈ Icc 1 M | L ∣ 1 + q * m} = {m ∈ Ioc 0 M | m ≡ v [MOD L]} := by
    ext m
    simp only [mem_filter, mem_Icc, mem_Ioc, hv]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
  rw [hset]
  have hcard := Nat.Ioc_filter_modEq_card 0 M hL v
  have h := floor_diff _ _ _ hcard (by
    rw [div_sub_div_same]
    refine div_nonneg ?_ (by positivity)
    push_cast
    linarith [(Nat.cast_nonneg M : (0 : ℚ) ≤ M)])
  convert h using 2
  push_cast
  ring

lemma lcm_coprime {q z d e : ℕ} (hq : q.Prime) (hd : d ∈ Dset q z) (he : e ∈ Dset q z) :
    Nat.Coprime q (Nat.lcm d e) := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro h
  have h2 : q ∣ d * e := h.trans (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
  rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
  · exact (mem_Dset.1 hd).2 h3
  · exact (mem_Dset.1 he).2 h3

/-- The Selberg sieve inequality for primes in the progression 1 mod q. -/
theorem sieve_bound {q z : ℕ} (hq : q.Prime) (hz : 1 ≤ z) (N : ℕ) :
    (#{p ∈ N.primesBelow | q ∣ p - 1} : ℝ) ≤
      z + ((N / q : ℕ) : ℝ) / G q z + (z : ℝ) ^ 6 := by
  have hq2 := hq.two_le
  have hq0 : 0 < q := hq.pos
  have hG : 0 < G q z := lt_of_lt_of_le one_pos (G_ge_one hq2 hz)
  -- the Λ² majorant
  let F : ℕ → ℝ := fun n => (∑ d ∈ Dset q z with d ∣ n, lam q z d) ^ 2
  have hF0 : ∀ n, 0 ≤ F n := fun n => sq_nonneg _
  have hsplit := card_filter_add_card_filter_not (s := {p ∈ N.primesBelow | q ∣ p - 1}) (fun p => p ≤ z)
  -- small primes
  have hsmall : #({p ∈ {p ∈ N.primesBelow | q ∣ p - 1} | p ≤ z}) ≤ z := by
    calc #({p ∈ {p ∈ N.primesBelow | q ∣ p - 1} | p ≤ z}) ≤ #(Icc 1 z) := by
          apply card_le_card
          intro p hp
          simp only [mem_filter, Nat.mem_primesBelow] at hp
          rw [mem_Icc]
          exact ⟨hp.1.1.2.one_lt.le, hp.2⟩
      _ = z := by simp
  -- large primes: majorize by the sieve
  have hlarge : (#({p ∈ {p ∈ N.primesBelow | q ∣ p - 1} | ¬ p ≤ z}) : ℝ) ≤
      ∑ m ∈ Icc 1 (N / q), F (1 + q * m) := by
    have hF1 : ∀ p ∈ {p ∈ {p ∈ N.primesBelow | q ∣ p - 1} | ¬ p ≤ z}, F p = 1 := by
      intro p hp
      simp only [mem_filter, Nat.mem_primesBelow] at hp
      have hpp := hp.1.1.2
      have hset : {d ∈ Dset q z | d ∣ p} = {1} := by
        ext d
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hd, hdp⟩
          rcases hpp.eq_one_or_self_of_dvd d hdp with h | h
          · exact h
          · exfalso
            have := le_of_mem_Dset hd
            omega
        · rintro rfl
          exact ⟨one_mem_Dset hq2 hz, one_dvd p⟩
      simp only [F]
      rw [hset, sum_singleton, lam_one hq2 hz, one_pow]
    have hsub : {p ∈ {p ∈ N.primesBelow | q ∣ p - 1} | ¬ p ≤ z} ⊆
        (Icc 1 (N / q)).image (fun m => 1 + q * m) := by
      intro p hp
      simp only [mem_filter, Nat.mem_primesBelow] at hp
      obtain ⟨⟨⟨hpN, hpp⟩, hqp⟩, -⟩ := hp
      have hp2 := hpp.two_le
      obtain ⟨m, hm⟩ := hqp
      refine mem_image.2 ⟨m, mem_Icc.2 ⟨?_, ?_⟩, by omega⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h
          omega
        · exact h
      · rw [Nat.le_div_iff_mul_le hq0]
        have : q * m < N := by omega
        nlinarith
    calc (#({p ∈ {p ∈ N.primesBelow | q ∣ p - 1} | ¬ p ≤ z}) : ℝ)
        = ∑ p ∈ {p ∈ {p ∈ N.primesBelow | q ∣ p - 1} | ¬ p ≤ z}, F p := by
          rw [sum_congr rfl hF1]
          simp
      _ ≤ ∑ p ∈ (Icc 1 (N / q)).image (fun m => 1 + q * m), F p :=
          sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hF0 p)
      _ = ∑ m ∈ Icc 1 (N / q), F (1 + q * m) := by
          rw [sum_image]
          intro a _ b _ h
          have h' : q * a = q * b := by simpa using h
          exact Nat.eq_of_mul_eq_mul_left hq0 h'
  -- expand the square
  have hexpand : ∑ m ∈ Icc 1 (N / q), F (1 + q * m) =
      ∑ d ∈ Dset q z, ∑ e ∈ Dset q z, lam q z d * lam q z e *
        (#{m ∈ Icc 1 (N / q) | Nat.lcm d e ∣ 1 + q * m} : ℝ) := by
    have hF : ∀ n, F n = ∑ d ∈ Dset q z, ∑ e ∈ Dset q z,
        if Nat.lcm d e ∣ n then lam q z d * lam q z e else 0 := by
      intro n
      simp only [F]
      rw [sq, sum_filter, sum_mul_sum]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      by_cases h1 : d ∣ n <;> by_cases h2 : e ∣ n <;> simp [h1, h2, Nat.lcm_dvd_iff]
    simp_rw [hF]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  -- main term and error
  have hmain : ∑ d ∈ Dset q z, ∑ e ∈ Dset q z, lam q z d * lam q z e *
      (#{m ∈ Icc 1 (N / q) | Nat.lcm d e ∣ 1 + q * m} : ℝ) ≤
      ((N / q : ℕ) : ℝ) / G q z + (z : ℝ) ^ 6 := by
    have hterm : ∀ d ∈ Dset q z, ∀ e ∈ Dset q z,
        lam q z d * lam q z e * (#{m ∈ Icc 1 (N / q) | Nat.lcm d e ∣ 1 + q * m} : ℝ) ≤
          ((N / q : ℕ) : ℝ) * (lam q z d * lam q z e / (Nat.lcm d e : ℝ)) + (z : ℝ) ^ 4 := by
      intro d hd e he
      have hL : 0 < Nat.lcm d e := Nat.lcm_pos (pos_of_mem_Dset hd) (pos_of_mem_Dset he)
      have hcnt := count_approx q (Nat.lcm d e) (N / q) hL (lcm_coprime hq hd he)
      have hld := abs_lam_le hq2 hz hd
      have hle := abs_lam_le hq2 hz he
      have hLpos : (0 : ℝ) < (Nat.lcm d e : ℝ) := by exact_mod_cast hL
      set c : ℝ := (#{m ∈ Icc 1 (N / q) | Nat.lcm d e ∣ 1 + q * m} : ℝ)
      set L : ℝ := (Nat.lcm d e : ℝ)
      have hL0 : L ≠ 0 := hLpos.ne'
      have hsplit2 : lam q z d * lam q z e * c =
          ((N / q : ℕ) : ℝ) * (lam q z d * lam q z e / L) +
            lam q z d * lam q z e * (c - ((N / q : ℕ) : ℝ) / L) := by
        field_simp
        ring
      rw [hsplit2]
      have herr : lam q z d * lam q z e * (c - ((N / q : ℕ) : ℝ) / L) ≤ (z : ℝ) ^ 4 := by
        calc lam q z d * lam q z e * (c - ((N / q : ℕ) : ℝ) / L)
            ≤ |lam q z d * lam q z e * (c - ((N / q : ℕ) : ℝ) / L)| := le_abs_self _
          _ = |lam q z d| * |lam q z e| * |c - ((N / q : ℕ) : ℝ) / L| := by
              rw [abs_mul, abs_mul]
          _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 * 1 := by
              apply mul_le_mul (mul_le_mul hld hle (abs_nonneg _) (by positivity)) hcnt
                (abs_nonneg _) (by positivity)
          _ = (z : ℝ) ^ 4 := by ring
      linarith
    calc ∑ d ∈ Dset q z, ∑ e ∈ Dset q z, lam q z d * lam q z e *
          (#{m ∈ Icc 1 (N / q) | Nat.lcm d e ∣ 1 + q * m} : ℝ)
        ≤ ∑ d ∈ Dset q z, ∑ e ∈ Dset q z,
          (((N / q : ℕ) : ℝ) * (lam q z d * lam q z e / (Nat.lcm d e : ℝ)) + (z : ℝ) ^ 4) := by
          apply sum_le_sum
          intro d hd
          apply sum_le_sum
          intro e he
          exact hterm d hd e he
      _ = ((N / q : ℕ) : ℝ) * (∑ d ∈ Dset q z, ∑ e ∈ Dset q z,
            lam q z d * lam q z e / (Nat.lcm d e : ℝ)) +
            (#(Dset q z) : ℝ) * ((#(Dset q z) : ℝ) * (z : ℝ) ^ 4) := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      _ ≤ ((N / q : ℕ) : ℝ) / G q z + (z : ℝ) ^ 6 := by
          rw [quad_lam hq2 hz]
          have hc : (#(Dset q z) : ℝ) ≤ z := by exact_mod_cast card_Dset_le q z
          have hc0 : (0 : ℝ) ≤ #(Dset q z) := Nat.cast_nonneg _
          have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
          have h4 : (0 : ℝ) ≤ (z : ℝ) ^ 4 := by positivity
          have : (#(Dset q z) : ℝ) * ((#(Dset q z) : ℝ) * (z : ℝ) ^ 4) ≤ (z : ℝ) ^ 6 := by
            calc (#(Dset q z) : ℝ) * ((#(Dset q z) : ℝ) * (z : ℝ) ^ 4)
                ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 4) := by
                  apply mul_le_mul hc _ (by positivity) hz0
                  exact mul_le_mul_of_nonneg_right hc h4
              _ = (z : ℝ) ^ 6 := by ring
          rw [mul_one_div]
          linarith
  have hsplitR : (#{p ∈ N.primesBelow | q ∣ p - 1} : ℝ) =
      (#({p ∈ {p ∈ N.primesBelow | q ∣ p - 1} | p ≤ z}) : ℝ) +
        (#({p ∈ {p ∈ N.primesBelow | q ∣ p - 1} | ¬ p ≤ z}) : ℝ) := by
    exact_mod_cast hsplit.symm
  have hsmallR : (#({p ∈ {p ∈ N.primesBelow | q ∣ p - 1} | p ≤ z}) : ℝ) ≤ z := by
    exact_mod_cast hsmall
  rw [hsplitR]
  linarith [hexpand ▸ hlarge]

end Artin.BT3
