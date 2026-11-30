/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

/-! EUID: the Euler-product identities EulerPow and EulerEntangled. -/

open Finset ArtinPrimitiveRootsConjecture
open scoped Classical

namespace Artin

lemma EUID_two_le (p : Nat.Primes) : (2:ℝ) ≤ ((p:ℕ):ℝ) := by
  exact_mod_cast p.2.two_le

lemma EUID_algA (x : ℝ) (hx : 2 ≤ x) :
    1 - x / (x * (x - 1)) = (1 - 1 / (x * (x - 1))) * (x * (x - 2) / (x ^ 2 - x - 1)) := by
  have h0 : x ≠ 0 := (by linarith : (0:ℝ) < x).ne'
  have h1 : x - 1 ≠ 0 := (by linarith : (0:ℝ) < x - 1).ne'
  have h0' : x * (x - 1) ≠ 0 := mul_ne_zero h0 h1
  have hq : x ^ 2 - x - 1 ≠ 0 := (by nlinarith : (0:ℝ) < x ^ 2 - x - 1).ne'
  have e1 : x / (x * (x - 1)) = 1 / (x - 1) := by field_simp
  have e2 : 1 - 1 / (x - 1) = (x - 2) / (x - 1) := by field_simp; ring
  have e3 : 1 - 1 / (x * (x - 1)) = (x ^ 2 - x - 1) / (x * (x - 1)) := by
    rw [eq_div_iff h0', sub_mul, one_div_mul_cancel h0', one_mul]; ring
  rw [e1, e2, e3, div_mul_div_comm, eq_div_iff (mul_ne_zero h0' hq), div_mul_eq_mul_div,
    div_eq_iff h1]
  ring

lemma EUID_algC (x : ℝ) (hx : 3 ≤ x) :
    -(x / (x * (x - 1))) / (1 - x / (x * (x - 1))) = 1 / (2 - x) := by
  have h0 : x ≠ 0 := (by linarith : (0:ℝ) < x).ne'
  have h1 : x - 1 ≠ 0 := (by linarith : (0:ℝ) < x - 1).ne'
  have e1 : x / (x * (x - 1)) = 1 / (x - 1) := by field_simp
  have e2 : 1 - 1 / (x - 1) = (x - 2) / (x - 1) := by field_simp; ring
  rw [e1, e2, neg_div, div_div_div_cancel_right₀ h1, ← div_neg]
  congr 1
  ring

lemma EUID_algD (x : ℝ) (hx : 2 ≤ x) :
    -(1 / (x * (x - 1))) / (1 - 1 / (x * (x - 1))) = 1 / (1 + x - x ^ 2) := by
  have h0 : x * (x - 1) ≠ 0 := (mul_pos (by linarith) (by linarith) : (0:ℝ) < x * (x - 1)).ne'
  have e2 : 1 - 1 / (x * (x - 1)) = (x * (x - 1) - 1) / (x * (x - 1)) := by
    rw [eq_div_iff h0, sub_mul, one_div_mul_cancel h0, one_mul]
  rw [e2, neg_div, div_div_div_cancel_right₀ h0, ← div_neg]
  congr 1
  ring

lemma EUID_nonneg (p : Nat.Primes) : 0 ≤ 1 / (((p:ℕ):ℝ) * (((p:ℕ):ℝ) - 1)) := by
  have := EUID_two_le p
  exact one_div_nonneg.2 (mul_nonneg (by linarith) (by linarith))

lemma EUID_summable : Summable (fun p : Nat.Primes => 1 / (((p:ℕ):ℝ) * (((p:ℕ):ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 2 * (1 / (n:ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 2
  have hs' : Summable (fun p : Nat.Primes => 2 * (1 / (((p:ℕ):ℝ)) ^ 2)) :=
    hs.comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le EUID_nonneg (fun p => ?_) hs'
  have hx := EUID_two_le p
  rw [mul_one_div, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
  nlinarith

lemma EUID_mult : Multipliable (fun p : Nat.Primes => 1 - 1 / (((p:ℕ):ℝ) * (((p:ℕ):ℝ) - 1))) :=
  multipliable_one_sub_of_summable
    (EUID_summable.congr fun p => (Real.norm_of_nonneg (EUID_nonneg p)).symm)

/-- The correction factor at a prime p dividing m. -/
noncomputable def EUID_C (p : ℕ) : ℝ := (p:ℝ) * ((p:ℝ) - 2) / ((p:ℝ) ^ 2 - (p:ℝ) - 1)

noncomputable def EUID_c (m : ℕ) (p : Nat.Primes) : ℝ :=
  if (p:ℕ) ∈ m.primeFactors then EUID_C p else 1

lemma EUID_factor (m : ℕ) (hm : m ≠ 0) (p : Nat.Primes) :
    1 - localFactor m p = (1 - 1 / (((p:ℕ):ℝ) * (((p:ℕ):ℝ) - 1))) * EUID_c m p := by
  unfold localFactor EUID_c EUID_C
  split_ifs with h
  · rw [Nat.gcd_eq_left (Nat.dvd_of_mem_primeFactors h)]
    exact EUID_algA _ (EUID_two_le p)
  · have hd : ¬ (p:ℕ) ∣ m := fun hd => h (Nat.mem_primeFactors.2 ⟨p.2, hd, hm⟩)
    rw [((Nat.Prime.coprime_iff_not_dvd p.2).2 hd).gcd_eq_one, Nat.cast_one, mul_one]

theorem EUID_tprod (m : ℕ) (hm : m ≠ 0) :
    ∏' q : Nat.Primes, (1 - localFactor m q) = ArtinConstant * powCorrectionFactor m := by
  have hc1 : ∀ p ∉ m.primeFactors.subtype Nat.Prime, EUID_c m p = 1 := by
    intro p hp
    unfold EUID_c
    rw [if_neg]
    intro h
    exact hp (Finset.mem_subtype.2 h)
  have hcm : Multipliable (EUID_c m) := multipliable_of_ne_finset_one hc1
  have hcp : ∏' p, EUID_c m p = powCorrectionFactor m := by
    rw [tprod_eq_prod (L := SummationFilter.unconditional Nat.Primes) (f := EUID_c m)
      (s := m.primeFactors.subtype Nat.Prime) hc1]
    have e1 : ∏ p ∈ m.primeFactors.subtype Nat.Prime, EUID_c m p =
        ∏ p ∈ m.primeFactors.subtype Nat.Prime, EUID_C (p:ℕ) :=
      Finset.prod_congr rfl fun p hp => if_pos (Finset.mem_subtype.1 hp)
    refine e1.trans ?_
    rw [Finset.prod_subtype_eq_prod_filter,
      Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    rfl
  rw [tprod_congr (EUID_factor m hm), EUID_mult.tprod_mul hcm, hcp]
  rfl

theorem eulerPow : EulerPow := by
  intro m s hm hs
  unfold hooleyDensity
  rw [if_neg hs, sub_zero, mul_one, EUID_tprod m hm.pos.ne']

lemma EUID_key (m b₀ : ℕ) (hm : Odd m) (hb0 : b₀ ≠ 0) :
    ∏ q ∈ b₀.primeFactors, (-(localFactor m q) / (1 - localFactor m q)) =
      (∏ p ∈ (b₀.gcd m).primeFactors, 1 / (2 - p : ℝ)) *
        (∏ p ∈ b₀.primeFactors \ m.primeFactors, 1 / (1 + p - p ^ 2 : ℝ)) := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  rw [Nat.primeFactors_gcd hb0 hm0, ← Finset.prod_inter_mul_prod_sdiff b₀.primeFactors m.primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun q hq => ?_
    have hqm : q ∈ m.primeFactors := (Finset.mem_inter.1 hq).2
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hqm
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hqd)
    have hq3 : (3:ℝ) ≤ q := by
      have := hqp.two_le
      have : 3 ≤ q := by omega
      exact_mod_cast this
    unfold localFactor
    rw [Nat.gcd_eq_left hqd]
    exact EUID_algC _ hq3
  · refine Finset.prod_congr rfl fun q hq => ?_
    have hq' := Finset.mem_sdiff.1 hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
    have hd : ¬ q ∣ m := fun hd => hq'.2 (Nat.mem_primeFactors.2 ⟨hqp, hd, hm0⟩)
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hqp.two_le
    unfold localFactor
    rw [((Nat.Prime.coprime_iff_not_dvd hqp).2 hd).gcd_eq_one, Nat.cast_one]
    exact EUID_algD _ hq2

theorem eulerEntangled : EulerEntangled := by
  intro m b hm hb
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hb0 : b.squarefreePart ≠ 0 := by
    intro h
    rw [h] at hb
    simp [Nat.ModEq] at hb
  have hz : (b.squarefreePart : ℤ) ≡ 1 [ZMOD 4] := by
    exact_mod_cast Int.natCast_modEq_iff.2 hb
  have habs : (b.squarefreePart : ℤ).natAbs = b.squarefreePart := by simp
  unfold hooleyDensity entanglementFactor
  rw [if_pos hz, EUID_tprod m hm0, habs, EUID_key m _ hm hb0]

end Artin

#print axioms Artin.eulerPow
#print axioms Artin.eulerEntangled
