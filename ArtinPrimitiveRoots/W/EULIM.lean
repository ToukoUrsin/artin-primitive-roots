/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

/-!
# EULIM: the Euler-product limit of the level sums (Artin.eulerLimit)
-/

open Filter Finset
open scoped Topology

namespace Artin

noncomputable section
open scoped Classical

/-- Multiplicativity of gcd(k,h)/(k φ(k)) over a set of distinct primes. -/
lemma eulim_gcd_totient_prod (h : ℕ) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    (Nat.gcd (∏ q ∈ T, q) h : ℝ) / (((∏ q ∈ T, q : ℕ) : ℝ) * (Nat.totient (∏ q ∈ T, q) : ℝ))
      = ∏ q ∈ T, localFactor h q := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hTa : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hpa : a.Prime := hT a (Finset.mem_insert_self a T)
    have hcop : Nat.Coprime a (∏ q ∈ T, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hpa (hTa q hq)).2 (fun e => ha (e ▸ hq))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih hTa]
    rw [Nat.totient_mul hcop, Nat.gcd_comm (a * ∏ q ∈ T, q) h, Nat.Coprime.gcd_mul h hcop,
      Nat.totient_prime hpa, Nat.gcd_comm h a, Nat.gcd_comm h (∏ q ∈ T, q)]
    unfold localFactor
    simp only [Nat.cast_mul, Nat.cast_sub hpa.one_le, Nat.cast_one]
    rw [div_mul_div_comm]
    ring

lemma eulim_kummerWeight_prod (h : ℕ) (s : ℤ) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    kummerWeight h s (∏ q ∈ T, q) =
      (if entangled s (∏ q ∈ T, q) then 2 else 1) * ∏ q ∈ T, localFactor h q := by
  rw [← eulim_gcd_totient_prod h T hT]
  unfold kummerWeight
  ring

lemma eulim_entangled_iff (s : ℤ) (hs : Squarefree s) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    entangled s (∏ q ∈ T, q) ↔ (s ≡ 1 [ZMOD 4] ∧ insert 2 s.natAbs.primeFactors ⊆ T) := by
  have h2 : 2 ∣ ∏ q ∈ T, q ↔ 2 ∈ T := by
    constructor
    · intro hd
      obtain ⟨q, hq, h2q⟩ := Nat.prime_two.prime.exists_mem_finset_dvd hd
      rwa [(Nat.prime_dvd_prime_iff_eq Nat.prime_two (hT q hq)).1 h2q]
    · intro h
      exact Finset.dvd_prod_of_mem _ h
  have hsd : s ∣ ((∏ q ∈ T, q : ℕ) : ℤ) ↔ s.natAbs.primeFactors ⊆ T := by
    rw [Int.dvd_natCast]
    have hsq : Squarefree s.natAbs := Int.squarefree_natAbs.2 hs
    constructor
    · intro hd p hp
      have := (Nat.primeFactors_mono hd
        (Finset.prod_ne_zero_iff.2 fun q hq => (hT q hq).ne_zero)) hp
      rwa [Nat.primeFactors_prod hT] at this
    · intro hsub
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  unfold entangled
  rw [h2, hsd, Finset.insert_subset_iff]
  tauto

lemma eulim_sum_powerset (g : ℕ → ℝ) (P : Finset ℕ) :
    ∑ T ∈ P.powerset, (-1 : ℝ) ^ #T * ∏ q ∈ T, g q = ∏ q ∈ P, (1 - g q) := by
  have key := Finset.prod_add (fun q => -g q) (fun _ => (1 : ℝ)) P
  beta_reduce at key
  simp only [Finset.prod_const_one, mul_one, Finset.prod_neg] at key
  rw [← key]
  exact Finset.prod_congr rfl fun q _ => by ring

lemma eulim_sum_superset (g : ℕ → ℝ) (P D : Finset ℕ) (hD : D ⊆ P) :
    ∑ T ∈ P.powerset, (if D ⊆ T then (-1 : ℝ) ^ #T * ∏ q ∈ T, g q else 0) =
      (∏ q ∈ D, (-g q)) * ∏ q ∈ P \ D, (1 - g q) := by
  have key := Finset.prod_add (fun q => -g q) (fun q => if q ∉ D then (1 : ℝ) else 0) P
  beta_reduce at key
  have lhs : ∏ q ∈ P, (-g q + if q ∉ D then (1 : ℝ) else 0) =
      (∏ q ∈ D, (-g q)) * ∏ q ∈ P \ D, (1 - g q) := by
    rw [← Finset.prod_sdiff hD, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun q hq => by rw [if_neg (not_not.2 hq), add_zero]
    · exact Finset.prod_congr rfl fun q hq => by
        rw [if_pos (Finset.mem_sdiff.1 hq).2]; ring
  rw [← lhs, key]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_boole, Finset.prod_neg]
  by_cases hDT : D ⊆ T
  · have : ∀ i ∈ P \ T, i ∉ D := fun i hi hiD => (Finset.mem_sdiff.1 hi).2 (hDT hiD)
    rw [if_pos hDT, if_pos this, mul_one]
  · have : ¬ ∀ i ∈ P \ T, i ∉ D := by
      intro hall
      apply hDT
      intro i hi
      by_contra hiT
      exact hall i (Finset.mem_sdiff.2 ⟨hD hi, hiT⟩) hi
    rw [if_neg hDT, if_neg this, mul_zero]

lemma eulim_lf_nonneg (h q : ℕ) (hq : q.Prime) : 0 ≤ localFactor h q := by
  unfold localFactor
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  apply div_nonneg (Nat.cast_nonneg _)
  nlinarith

lemma eulim_lf_lt_one (h : ℕ) (hh : Odd h) (q : ℕ) (hq : q.Prime) : localFactor h q < 1 := by
  unfold localFactor
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hpos : (0:ℝ) < (q:ℝ) * ((q:ℝ) - 1) := by nlinarith
  rw [div_lt_one hpos]
  rcases hq.eq_two_or_odd' with rfl | hodd
  · have : Nat.gcd 2 h = 1 := Nat.coprime_two_left.2 hh
    rw [this]
    norm_num
  · have hq3' : 3 ≤ q := by
      have := hq.two_le
      rcases hodd with ⟨k, hk⟩
      omega
    have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq3'
    have hg : (Nat.gcd q h : ℝ) ≤ q := by
      exact_mod_cast Nat.le_of_dvd hq.pos (Nat.gcd_dvd_left q h)
    nlinarith

lemma eulim_lf_two (h : ℕ) (hh : Odd h) : localFactor h 2 = 1 / 2 := by
  have : Nat.gcd 2 h = 1 := Nat.coprime_two_left.2 hh
  unfold localFactor
  rw [this]
  norm_num

lemma eulim_lf_le (h q : ℕ) (hh : 0 < h) (hq : q.Prime) :
    localFactor h q ≤ 2 * h * (1 / (q:ℝ) ^ 2) := by
  unfold localFactor
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq0 : (0:ℝ) < q := by linarith
  have hg : (Nat.gcd q h : ℝ) ≤ h := by
    exact_mod_cast Nat.le_of_dvd hh (Nat.gcd_dvd_right q h)
  have hpos : (0:ℝ) < (q:ℝ) * ((q:ℝ) - 1) := by nlinarith
  rw [mul_one_div, div_le_div_iff₀ hpos (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg (q:ℝ)),
    mul_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h) (mul_nonneg hq0.le (by linarith : (0:ℝ) ≤ q - 2))]

/-- The finite identity: once y is large, the level sum is an Euler product times the
entanglement correction. -/
lemma eulim_level_eq (h : ℕ) (s : ℤ) (hh : Odd h) (hs : Squarefree s) (y : ℕ)
    (hy : s ≡ 1 [ZMOD 4] → insert 2 s.natAbs.primeFactors ⊆ y.primesBelow) :
    ∑ T ∈ y.primesBelow.powerset, (-1 : ℝ) ^ #T * kummerWeight h s (∏ q ∈ T, q) =
      (∏ q ∈ y.primesBelow, (1 - localFactor h q)) *
        (1 - if s ≡ 1 [ZMOD 4] then
          ∏ q ∈ s.natAbs.primeFactors, (-(localFactor h q) / (1 - localFactor h q)) else 0) := by
  have hTp : ∀ T ∈ y.primesBelow.powerset, ∀ q ∈ T, q.Prime := fun T hT q hq =>
    Nat.prime_of_mem_primesBelow (Finset.mem_powerset.1 hT hq)
  by_cases h1 : s ≡ 1 [ZMOD 4]
  · set D := insert 2 s.natAbs.primeFactors with hDdef
    have step : ∀ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T * kummerWeight h s (∏ q ∈ T, q) =
          (-1 : ℝ) ^ #T * ∏ q ∈ T, localFactor h q +
            (if D ⊆ T then (-1 : ℝ) ^ #T * ∏ q ∈ T, localFactor h q else 0) := by
      intro T hT
      rw [eulim_kummerWeight_prod h s T (hTp T hT)]
      by_cases hE : entangled s (∏ q ∈ T, q)
      · have := (eulim_entangled_iff s hs T (hTp T hT)).1 hE
        rw [if_pos hE, if_pos this.2]
        ring
      · have hDT : ¬ D ⊆ T := fun hd => hE ((eulim_entangled_iff s hs T (hTp T hT)).2 ⟨h1, hd⟩)
        rw [if_neg hE, if_neg hDT]
        ring
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, eulim_sum_powerset,
      eulim_sum_superset _ _ _ (hy h1), if_pos h1]
    have h2pf : 2 ∉ s.natAbs.primeFactors := by
      intro h2
      have h2s : (2:ℤ) ∣ s := Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h2)
      obtain ⟨c, hc⟩ := h2s
      unfold Int.ModEq at h1
      omega
    have hne : ∀ q ∈ s.natAbs.primeFactors, 1 - localFactor h q ≠ 0 := fun q hq =>
      (sub_pos.2 (eulim_lf_lt_one h hh q (Nat.prime_of_mem_primeFactors hq))).ne'
    have hQR : (∏ q ∈ s.natAbs.primeFactors, (-(localFactor h q) / (1 - localFactor h q))) *
        ∏ q ∈ s.natAbs.primeFactors, (1 - localFactor h q) =
          ∏ q ∈ s.natAbs.primeFactors, (-(localFactor h q)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun q hq => div_mul_cancel₀ _ (hne q hq)
    rw [← Finset.prod_sdiff (hy h1)]
    rw [hDdef, Finset.prod_insert h2pf, Finset.prod_insert h2pf, eulim_lf_two h hh]
    set X := ∏ q ∈ y.primesBelow \ insert 2 s.natAbs.primeFactors, (1 - localFactor h q)
    set Q := ∏ q ∈ s.natAbs.primeFactors, (1 - localFactor h q)
    set R := ∏ q ∈ s.natAbs.primeFactors, (-(localFactor h q) / (1 - localFactor h q))
    set N := ∏ q ∈ s.natAbs.primeFactors, (-(localFactor h q))
    have : R * Q = N := hQR
    linear_combination ((1:ℝ) / 2 * X) * this
  · have step : ∀ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T * kummerWeight h s (∏ q ∈ T, q) =
          (-1 : ℝ) ^ #T * ∏ q ∈ T, localFactor h q := by
      intro T hT
      rw [eulim_kummerWeight_prod h s T (hTp T hT)]
      have hE : ¬ entangled s (∏ q ∈ T, q) := fun hE =>
        h1 ((eulim_entangled_iff s hs T (hTp T hT)).1 hE).1
      rw [if_neg hE]
      ring
    rw [Finset.sum_congr rfl step, eulim_sum_powerset, if_neg h1]
    ring

/-- The partial Euler products converge to the infinite product over the primes. -/
lemma eulim_tendsto_prod (h : ℕ) (hh : Odd h) :
    Tendsto (fun y : ℕ => ∏ q ∈ y.primesBelow, (1 - localFactor h q)) atTop
      (𝓝 (∏' q : Nat.Primes, (1 - localFactor h q))) := by
  have hh0 : 0 < h := hh.pos
  have hsum : Summable (fun q : Nat.Primes => ‖localFactor h q‖) := by
    have hbig : Summable (fun n : ℕ => 2 * (h:ℝ) * (1 / (n:ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
    refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_)
      (hbig.comp_injective Nat.Primes.coe_nat_injective)
    rw [Real.norm_of_nonneg (eulim_lf_nonneg h q q.2)]
    exact eulim_lf_le h q hh0 q.2
  have hm : Multipliable (fun q : Nat.Primes => 1 - localFactor h q) :=
    multipliable_one_sub_of_summable hsum
  let F : ℕ → ℝ := fun n => 1 - localFactor h n
  have hp' : HasProd (Set.mulIndicator {p | Nat.Prime p} F)
      (∏' q : Nat.Primes, (1 - localFactor h q)) := by
    rw [← hasProd_subtype_iff_mulIndicator]
    exact hm.hasProd
  have H (n : ℕ) : ∏ i ∈ range n, Set.mulIndicator {p | Nat.Prime p} F i =
      ∏ p ∈ n.primesBelow, (1 - localFactor h p) :=
    prod_mulIndicator_eq_prod_filter (range n) (fun _ ↦ F) (fun _ ↦ {p | Nat.Prime p}) id
  have := hp'.tendsto_prod_nat
  simpa only [H] using this

theorem eulerLimit : EulerLimit := by
  intro h s hh hs _
  unfold hooleyDensity
  refine ((eulim_tendsto_prod h hh).mul_const _).congr' ?_
  filter_upwards [eventually_ge_atTop (s.natAbs + 3)] with y hy
  symm
  apply eulim_level_eq h s hh hs y
  intro _ q hq
  rw [Nat.mem_primesBelow]
  rcases Finset.mem_insert.1 hq with rfl | hq'
  · exact ⟨by omega, Nat.prime_two⟩
  · have hp := Nat.prime_of_mem_primeFactors hq'
    have hle := Nat.le_of_mem_primeFactors hq'
    exact ⟨by omega, hp⟩

end

end Artin

#print axioms Artin.eulerLimit
